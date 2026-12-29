module

public import InvariantTensorRank.Domains

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι J D M : Type} {n : ℕ} {I : ι → Type}
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {g : J → ∀ i, I i} {e : J × D ↪ Fin n}

abbrev Tag (e : J × D ↪ Fin n) := Exterior e ⊕ J

def tag (e : J × D ↪ Fin n) (a : Fin n) : Tag e :=
  if h : a ∈ Set.range e then Sum.inr (h.choose).1 else Sum.inl ⟨a,h⟩

def pointAt (e : J × D ↪ Fin n) (b : J → D) : Tag e → Fin n :=
  Sum.elim Subtype.val (fun j => e (j,b j))

theorem tag_at (e : J × D ↪ Fin n) (b : J → D) (a : Tag e) :
    tag e (pointAt e b a) = a := by
  cases a with
  | inl a => simp [pointAt,tag,a.property]
  | inr j =>
    have h : e (j,b j) ∈ Set.range e := ⟨_,rfl⟩
    simp only [pointAt,Sum.elim_inr,tag,dite_eq_left h,e.injective h.choose_spec]

variable (L : Layout p z g e)

def required (i : ι) : Tag e → I i := Sum.elim (L.ref i) (fun j => g j i)

theorem required_at (i : ι) (b : J → D) (a : Tag e) :
    (L.word i b).val (pointAt e b a) = required L i a := by
  cases a with
  | inl a => exact L.outside i b a
  | inr j => simp [pointAt,required,L.inside]

theorem forced_point (i : ι) (b : J → D) (a : Fin n) (h : (L.word i b).val a ≠ z i) :
    pointAt e b (tag e a) = a := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨⟨j,d⟩,rfl⟩ := ha
    rw [L.inside] at h
    have hd : d = b j := by by_contra hn; simp [hn] at h
    subst d
    exact congrArg (pointAt e b) (tag_at e b (Sum.inr j))
  simp [pointAt,tag,ha]

variable (h : M → ∀ i, I i) (u : ι → J → D)

def compatible (a : M → Tag e) : Prop :=
  (∀ r s i, a r = a s → active z h r i → active z h s i → r = s) ∧
    ∀ r i, active z h r i → h r i = required L i (a r)

def agree (z : ∀ i, I i) (h : M → ∀ i, I i) (u : ι → J → D) (a : M → Tag e) : Prop :=
  ∀ r j, a r = Sum.inr j → ∀ i k, active z h r i → active z h r k → u i j = u k j

theorem tag_of_legal {f : M → Fin n}
    (hf : legal p z h f (fun i => L.word i (u i))) :
    compatible L h (tag e ∘ f) ∧ agree z h u (tag e ∘ f) := by
  have he (r i) (hr : active z h r i) : pointAt e (u i) (tag e (f r)) = f r :=
    forced_point L i _ _ (by rw [← hf.2 r i hr]; exact hr)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r s i e' hr hs
    exact hf.1 _ _ i ((he r i hr).symm.trans
      ((congrArg (pointAt e (u i)) e').trans (he s i hs))) hr hs
  · intro r i hr
    rw [← required_at L i (u i),Function.comp_apply,he _ _ hr]
    exact hf.2 _ _ hr
  · intro r j hj i k hi hk
    change tag e (f r) = Sum.inr j at hj
    have h1 := he r i hi
    have h2 := he r k hk
    rw [hj] at h1 h2
    exact congrArg Prod.snd (e.injective (h1.trans h2.symm))

theorem legal_of_tag (pick : M → ι) (hp : ∀ r, active z h r (pick r))
    {a : M → Tag e} (ha : compatible L h a) (hu : agree z h u a) :
    legal p z h (fun r => pointAt e (u (pick r)) (a r)) (fun i => L.word i (u i)) := by
  constructor
  · intro r s i he hr hs
    exact ha.1 r s i ((tag_at e _ _).symm.trans
      ((congrArg (tag e) he).trans (tag_at e _ _))) hr hs
  intro r i hi
  rw [ha.2 _ _ hi,← required_at L i (u i)]
  apply congrArg (L.word i (u i)).val
  change pointAt e (u i) (a r) = pointAt e (u (pick r)) (a r)
  cases e' : a r with
  | inl b => rfl
  | inr j =>
    change e (j,u i j) = e (j,u (pick r) j)
    rw [hu r j e' i _ hi (hp r)]

variable [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype M] [∀ i, DecidableEq (I i)]

omit [DecidableEq ι] in
theorem incidence_tags [Nonempty ι] (K : Type*) [Field K] (hs : shared z h) :
    incidence p z K h (fun i => L.word i (u i)) =
      ∑ a : M → Tag e, if compatible L h a ∧ agree z h u a then 1 else 0 := by
  choose pick hp using fun r => hs r (Classical.arbitrary ι)
  rw [incidence_sum,Finset.sum_boole,Finset.sum_boole]
  congr 1
  apply Finset.card_bij' (fun f _ => tag e ∘ f)
    (fun a _ r => pointAt e (u (pick r)) (a r))
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tag_of_legal L h u (Finset.mem_filter.mp hf).2⟩
  · intro a ha
    obtain ⟨hc,hu⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      legal_of_tag L h u pick (fun r => (hp r).1) hc hu⟩
  · intro f hf
    funext r
    have hleg := (Finset.mem_filter.mp hf).2
    exact forced_point L _ _ _ (by rw [← hleg.2 _ _ (hp r).1]; exact (hp r).1)
  · intro a _
    funext r
    exact tag_at _ _ _

end Requests
end InvariantTensorRank
