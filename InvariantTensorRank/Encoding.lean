module

public import InvariantTensorRank.Broadcast

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K] {ι M H Q V : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype M] [Fintype H] [Fintype Q] [Fintype V]
variable {I : ι → Type} [∀ i, DecidableEq (I i)] {n : ℕ}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (g : M → ∀ i, I i)

def active (j : M) (i : ι) : Prop := g j i ≠ z i

def fits (e : Fin n ↪ V) (i : ι) (x : Content (p i)) (v : M → V) : Prop :=
  (∀ j k, v j = v k → active z g j i → active z g k i → j = k) ∧
    ∀ j, active z g j i → ∃ a, e a = v j ∧ g j i = x.val a

omit [Fintype ι] [DecidableEq ι] [Fintype M] [Fintype V] [∀ i, DecidableEq (I i)] in
theorem fits_iff (e : Fin n ↪ V) (x : ∀ i, Content (p i)) (f : M → Fin n) :
    (∀ i, fits p z g e i (x i) (e ∘ f)) ↔ legal p z g f x := by
  constructor
  · intro h
    refine ⟨fun j k i he => (h i).1 j k (congrArg e he),fun j i hj => ?_⟩
    obtain ⟨a,ha,he⟩ := (h i).2 j hj
    exact (e.injective ha) ▸ he
  · rintro ⟨hv,hm⟩ i
    exact ⟨fun j k he => hv j k i (e.injective he),fun j hj => ⟨_,rfl,hm _ _ hj⟩⟩

omit [DecidableEq ι] in
theorem encode [Nonempty ι] (h : shared z g) (e : Fin n ↪ V)
    (x : ∀ i, Content (p i)) :
    incidence p z K g x =
      ∑ v : M → V, if ∀ i, fits p z g e i (x i) v then 1 else 0 := by
  rw [incidence_sum]
  let F := fun f : M → Fin n => e ∘ f
  have hF : Function.Injective F := fun _ _ he => funext fun j => e.injective (congrFun he j)
  refine Fintype.sum_of_injective F hF _ _ ?_ (fun f => if_congr (fits_iff p z g e x f).symm rfl rfl)
  intro v hv
  apply ite_eq_right
  intro he
  apply hv
  have hex (j : M) : ∃ a, e a = v j := by
    obtain ⟨k,hk,_⟩ := h j (Classical.arbitrary ι)
    obtain ⟨a,ha,_⟩ := (he k).2 j hk
    exact ⟨_,ha⟩
  choose f hf using hex
  exact ⟨f,funext hf⟩

def piece (K : Type*) [Field K] (e : Fin n ↪ H × Q) (a : M → H)
    (x : ∀ i, Content (p i)) : K :=
  ∑ y : M → Q, if ∀ i, fits p z g e i (x i) (fun j => (a j,y j)) then 1 else 0

omit [DecidableEq ι] in
theorem piece_sum [Nonempty ι] (h : shared z g) (e : Fin n ↪ H × Q) :
    incidence p z K g = ∑ a, piece p z g K e a := by
  funext x
  rw [encode p z g h e,← Equiv.sum_comp
    (Equiv.arrowProdEquivProdArrow M (fun _ => H) (fun _ => Q)).symm,
    Fintype.sum_prod_type,Finset.sum_apply]
  rfl

omit [DecidableEq ι] [Fintype H] [∀ i, DecidableEq (I i)] in
theorem piece_perm (e : Fin n ↪ H × Q) (a : M → H)
    (σ : Perm M) (hs : ∀ j, g (σ j) = g j) :
    piece p z g K e (a ∘ σ) = piece p z g K e a := by
  funext x
  symm
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Q)) _ _ fun y => ?_
  refine if_congr ?_ rfl rfl
  change (∀ i, fits p z g e i (x i) (fun j => (a j,y j))) ↔
    ∀ i, fits p z g e i (x i) (fun j => (a (σ j), y (σ j)))
  constructor
  · intro h i
    refine ⟨fun j k he hj hk => σ.injective ((h i).1 _ _ he ?_ ?_),fun j hj => ?_⟩
    · simpa only [active,hs] using hj
    · simpa only [active,hs] using hk
    simpa only [hs] using (h i).2 (σ j) (by simpa only [active,hs] using hj)
  · intro h i
    constructor
    · intro j k he hj hk
      obtain ⟨l,rfl⟩ := σ.surjective j
      obtain ⟨r,rfl⟩ := σ.surjective k
      exact congrArg σ ((h i).1 l r he (by simpa only [active,hs] using hj)
        (by simpa only [active,hs] using hk))
    intro j hj
    obtain ⟨l,rfl⟩ := σ.surjective j
    simpa only [hs] using (h i).2 l (by simpa only [active,hs] using hj)

omit [Fintype H] in
theorem piece_rank [∀ i, Fintype (I i)] (e : Fin n ↪ H × Q) (d : Q) (a : M → H) :
    rank (piece p z g K e a) ≤ rank (broadcast d (active z g) K) ∧
      asymptoticRank (piece p z g K e a) ≤ asymptoticRank (broadcast d (active z g) K) := by
  let F := fun (i : ι) (t : Content (p i)) (b : M → Q) =>
    if fits p z g e i t (fun j => (a j,b j)) then (1 : K) else 0
  have he : piece p z g K e a = localMap (broadcast d (active z g) K) F := by
    funext x
    rw [broadcast_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hv (i : ι) : fits p z g e i (x i) (fun j => (a j,view d (active z g) i y j)) ↔
        fits p z g e i (x i) (fun j => (a j,y j)) := by
      constructor
      · rintro ⟨h,h'⟩
        exact ⟨fun j k he hj hk => h j k (by simpa only [view,hj,hk,ite_true]) hj hk,
          fun j hj => by simpa only [view,hj,ite_true] using h' j hj⟩
      · rintro ⟨h,h'⟩
        exact ⟨fun j k he hj hk => h j k (by simpa only [view,hj,hk,ite_true] using he) hj hk,
          fun j hj => by simpa only [view,hj,ite_true] using h' j hj⟩
    simp only [F,hv,Finset.prod_boole,Finset.mem_univ,true_implies]
  rw [he]
  exact ⟨localMap_rank _ _,localMap_asymptotic _ _⟩

end Requests
end InvariantTensorRank
