module

public import InvariantTensorRank.Unlabelled

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {Q H : Type} {n r : ℕ} (e : Fin n ↪ H × Q)

/-- Pick one labelling per multiset and reorder it to its prescribed high digits. -/
def highDigit (s : Sym (Fin n) r) : Sym H r :=
  profile (fun j => (e (rep s j)).1)

def digitOrder (s : Sym (Fin n) r) : Perm (Fin r) :=
  (perm_of_profile (x := rep (highDigit e s)) (y := fun j => (e (rep s j)).1)
    (profile_rep _)).choose

def lowDigit (s : Sym (Fin n) r) (j : Fin r) : Q :=
  (e (rep s (digitOrder e s j))).2

theorem digits_spec (s : Sym (Fin n) r) (j : Fin r) :
    (rep (highDigit e s) j, lowDigit e s j) = e (rep s (digitOrder e s j)) := by
  exact Prod.ext (congrFun (perm_of_profile (x := rep (highDigit e s))
    (y := fun j => (e (rep s j)).1) (profile_rep _)).choose_spec j).symm rfl

theorem digits_inj {a b : Sym (Fin n) r} (hh : highDigit e a = highDigit e b)
    (hl : lowDigit e a = lowDigit e b) : a = b := by
  have h : rep a ∘ digitOrder e a = rep b ∘ digitOrder e b := by
    funext j
    apply e.injective
    simp only [Function.comp_apply,← digits_spec,hh,hl]
  simpa only [profile_perm,profile_rep] using congrArg profile h

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype Q] [Fintype H] [DecidableEq H]
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)

def digitFits (a : ∀ v, Sym H (m v)) (i : ι) (x : Content (p i)) (y : Tickets m → Q) : Prop :=
  fits p z Sigma.fst e i x (fun j => (canonical m a j,y j)) ∧
  ∀ j : Tickets m, j.1 i ≠ z i →
    ∃ s : Sym (Fin n) (m j.1), highDigit e s = a j.1 ∧
      lowDigit e s = fun t => y ⟨j.1,t⟩

def digitCode (s : ∀ v, Sym (Fin n) (m v)) :
    (∀ v, Sym H (m v)) × (Tickets m → Q) :=
  (fun v => highDigit e (s v), fun j => lowDigit e (s j.1) j.2)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q] [Fintype H] [DecidableEq H]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem digitCode_injective : Function.Injective (digitCode e m) := by
  intro a b h
  funext v
  exact digits_inj e (congrFun (congrArg Prod.fst h) v)
    (funext fun t => congrFun (congrArg Prod.snd h) ⟨v,t⟩)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q] [Fintype H] [DecidableEq H]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem digitFits_iff (s : ∀ v, Sym (Fin n) (m v)) (x : ∀ i, Content (p i)) :
    (∀ i, digitFits e p z m (digitCode e m s).1 i (x i) (digitCode e m s).2) ↔
    legal p z Sigma.fst (canonical m s) x := by
  let σ := sigmaCongrRight fun v => digitOrder e (s v)
  have he : (fun j => (canonical m (digitCode e m s).1 j,(digitCode e m s).2 j)) =
      e ∘ (canonical m s ∘ σ) := funext fun j => digits_spec e _ _
  have hl : (∀ i, fits p z Sigma.fst e i (x i)
      (fun j => (canonical m (digitCode e m s).1 j,(digitCode e m s).2 j))) ↔
      legal p z Sigma.fst (canonical m s) x := by
    rw [he,fits_iff]
    exact legal_reindex p z σ Sigma.fst _ x
  exact ⟨fun h => hl.mp (fun i => (h i).1),
    fun h i => ⟨hl.mpr h i,fun j _ => ⟨s j.1,rfl,rfl⟩⟩⟩

omit [Fintype ι] [DecidableEq ι] [Fintype Q] [Fintype H] [DecidableEq H]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem digitFits_code (hg : shared z (M := Tickets m) Sigma.fst)
    (x : ∀ i, Content (p i)) (a : ∀ v, Sym H (m v)) (y : Tickets m → Q)
    (h : ∀ i, digitFits e p z m a i (x i) y) : (a,y) ∈ Set.range (digitCode e m) := by
  have hf (v) : ∃ s : Sym (Fin n) (m v), highDigit e s = a v ∧
      lowDigit e s = fun t => y ⟨v,t⟩ := by
    by_cases h0 : m v = 0
    · have hempty : IsEmpty (Fin (m v)) := by rw [h0]; infer_instance
      let f : Fin (m v) → Fin n := isEmptyElim
      refine ⟨profile f,?_,funext fun t => isEmptyElim t⟩
      exact (congrArg profile (show (fun j => (e (rep (profile f) j)).1) =
        rep (a v) from funext fun j => isEmptyElim j)).trans (profile_rep _)
    let j : Tickets m := ⟨v,⟨0,Nat.pos_of_ne_zero h0⟩⟩
    obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι)
    exact (h i).2 j hi
  choose s hs hl using hf
  exact ⟨s,Prod.ext (funext hs) (funext fun j => congrFun (hl j.1) j.2)⟩

def digitMap (K : Type*) [Field K] (a : ∀ v, Sym H (m v))
    (i : ι) (x : Content (p i)) (y : Tickets m → Q) : K :=
  if digitFits e p z m a i x y then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q] [Fintype H] [DecidableEq H]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem digitFits_view (d : Q) (a : ∀ v, Sym H (m v))
    (i : ι) (x : Content (p i)) (y : Tickets m → Q) :
    digitFits e p z m a i x (view d (active z (M := Tickets m) Sigma.fst) i y) ↔
    digitFits e p z m a i x y := by
  constructor
  · rintro ⟨⟨h,h'⟩,hv⟩
    refine ⟨⟨fun j k he hj hk => h j k (by simpa only [view,hj,hk,ite_true]) hj hk,
      fun j hj => by simpa only [view,hj,ite_true] using h' j hj⟩,fun j hj => ?_⟩
    simpa [view,active,hj] using hv j hj
  · rintro ⟨⟨h,h'⟩,hv⟩
    refine ⟨⟨fun j k he hj hk => h j k (by simpa only [view,hj,hk,ite_true] using he) hj hk,
      fun j hj => by simpa only [view,hj,ite_true] using h' j hj⟩,fun j hj => ?_⟩
    simpa [view,active,hj] using hv j hj

omit [Nonempty ι] in
theorem digit_broadcast_map {M : Type} [Fintype M] [di : DecidableEq M]
    (d : Q) (w : M → ι → Prop) {J : ι → Type*}
    (F : ∀ i, J i → (M → Q) → K) (x : ∀ i, J i) :
    localMap (broadcast d w K) F x = ∑ y, ∏ i, F i (x i) (view d w i y) := by
  have h : di = Classical.typeDecidableEq M := Subsingleton.elim _ _
  subst di
  exact broadcast_map d w F x

theorem unlabelled_encode (K : Type*) [Field K] (hg : shared z (M := Tickets m) Sigma.fst)
    (d : Q) :
    unlabelled p z K m = ∑ a, localMap (broadcast d (active z (M := Tickets m) Sigma.fst) K) (digitMap e p z m K a) := by
  funext x
  let F := fun b : (∀ v, Sym H (m v)) × (Tickets m → Q) =>
    if ∀ i, digitFits e p z m b.1 i (x i) b.2 then (1 : K) else 0
  have hs : unlabelled p z K m x = ∑ b, F b := by
    rw [unlabelled,unlabelledCount,count_true,Nat.cast_sum]
    refine Fintype.sum_of_injective _ (digitCode_injective e m) _ F ?_ ?_
    · rintro ⟨a,y⟩ h
      exact ite_eq_right fun hx => h (digitFits_code e p z m hg x a y hx)
    intro s
    unfold F
    rw [apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]
    exact if_congr (digitFits_iff e p z m s x).symm rfl rfl
  rw [hs,Fintype.sum_prod_type,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [digit_broadcast_map]
  refine Finset.sum_congr (by ext; simp) fun y _ => ?_
  simp only [F,digitMap,digitFits_view,Finset.prod_boole,Finset.mem_univ,true_implies]

include e in
theorem unlabelled_rank (hg : shared z (M := Tickets m) Sigma.fst) (d : Q) :
    (rank (unlabelled p z K m) : ℝ) ≤
      2 ^ (Fintype.card (∀ i, I i) * Fintype.card H + ∑ j, m j) *
        rank (sharing d z K m) := by
  rw [unlabelled_encode e p z m K hg d]
  let D := fun a => localMap (sharing d z K m) (digitMap e p z m K a)
  let R := rank (sharing d z K m)
  refine (rank_sum_le _ D (R : ℝ) (fun _ _ => Nat.cast_le.mpr (localMap_rank _ _))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Finset.card_univ]
  exact_mod_cast summary_card (H := H) m

end Requests
end InvariantTensorRank
