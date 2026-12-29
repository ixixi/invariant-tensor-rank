module

public import InvariantTensorRank.Orbit

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests

open Equiv Word Tensor
open scoped Classical

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {M : Type} [Fintype M]
variable {I : ι → Type*} [∀ i, DecidableEq (I i)] {n : ℕ}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)

def valid (g : M → ∀ i, I i) (f : M → Fin n) : Prop :=
  ∀ j k i, f j = f k → g j i ≠ z i → g k i ≠ z i → j = k

def matchesAt (g : M → ∀ i, I i) (f : M → Fin n) (x : ∀ i, Content (p i)) : Prop :=
  ∀ j i, g j i ≠ z i → g j i = (x i).val (f j)

/-- Labelled requests, with disjointness required only on shared legs. -/
def incidence (K : Type*) [Field K] (g : M → ∀ i, I i) : (∀ i, Content (p i)) → K :=
  ∑ f : M → Fin n, if valid z g f then placed p z K g f else 0

omit [DecidableEq ι] in
theorem placed_test (g : M → ∀ i, I i) (f : M → Fin n)
    (x : ∀ i, Content (p i)) :
    placed p z K g f x = if matchesAt p z g f x then 1 else 0 := by
  have he (j : M) : mark K z (g j) (read p x (f j)) =
      if ∀ i, g j i = z i ∨ g j i = (x i).val (f j) then 1 else 0 := by
    unfold mark test
    rw [Finset.prod_boole (p := fun i => g j i = z i ∨ g j i = read p x (f j) i)]
    simp [read]
  simp only [placed,he,Finset.prod_boole,Finset.mem_univ,true_implies]
  exact if_congr (by simp [matchesAt,or_iff_not_imp_left]) rfl rfl

omit [DecidableEq ι] in
theorem incidence_invariant (g : M → ∀ i, I i) : contentInvariant p (incidence p z K g) := by
  intro σ x
  let E : Perm (M → Fin n) := ⟨fun f => σ ∘ f,fun f => σ.symm ∘ f,
    fun f => funext fun _ => σ.symm_apply_apply _,fun f => funext fun _ => σ.apply_symm_apply _⟩
  simp only [incidence, Finset.sum_apply]
  refine Fintype.sum_equiv E _ _ fun f => ?_
  have he : valid z g (E f) ↔ valid z g f := by
    simp [valid,E]
  simp only [he]
  split <;> rfl

omit [DecidableEq ι] in
theorem incidence_split (g : M → ∀ i, I i) :
    incidence p z K g = distinct p z K g +
      ∑ f : {f : M → Fin n // ¬ Function.Injective f},
        if valid z g f.val then placed p z K g f.val else 0 := by
  unfold incidence
  rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective]
  congr 1
  let E : {f : M → Fin n // Function.Injective f} ≃ (M ↪ Fin n) :=
    ⟨fun f => ⟨_,f.property⟩,fun f => ⟨_,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv E _ _ fun f =>
    ite_eq_left (show valid z g f.val from fun _ _ _ he _ _ => f.property he)

def merged (g : M → ∀ i, I i) (f : M → Fin n) (a : Fin n) (i : ι) : I i :=
  if h : ∃ j, f j = a ∧ g j i ≠ z i then g h.choose i else z i

omit [Fintype ι] [DecidableEq ι] in
theorem merged_spec (g : M → ∀ i, I i) {f : M → Fin n} (h : valid z g f)
    (j : M) (i : ι) (hj : g j i ≠ z i) :
    merged z g f (f j) i = g j i := by
  have he : ∃ k, f k = f j ∧ g k i ≠ z i := ⟨j,rfl,hj⟩
  rw [merged,dite_eq_left he,h _ _ _ he.choose_spec.1 he.choose_spec.2 hj]

omit [DecidableEq ι] in
theorem merge_positions (g : M → ∀ i, I i) {f : M → Fin n} (h : valid z g f) :
    placed p z K g f = placed p z K (fun a : Finset.univ.image f => merged z g f a.val)
      Subtype.val := by
  funext x
  rw [placed_test,placed_test]
  refine if_congr ⟨fun hm a i hi => ?_,fun hm j i hj => ?_⟩ rfl rfl
  · dsimp only at hi ⊢
    unfold merged at *
    split_ifs at hi ⊢ with he
    · have h' := hm _ _ he.choose_spec.2
      rwa [he.choose_spec.1] at h'
    · contradiction
  · let a : Finset.univ.image f := ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    have he : merged z g f a.val i = g j i := merged_spec z g h j i hj
    exact he.symm.trans (hm a i (by dsimp only; rwa [he]))


omit [Fintype ι] [∀ i, DecidableEq (I i)] [DecidableEq ι] in
theorem stable_sum (X : (∀ i, Content (p i)) → K) (h : contentInvariant p X) :
    average p X = (Fintype.card (Perm (Fin n)) : K) • X := by
  ext x
  change symmetrize p X x = _
  simp [symmetrize,h _ _,nsmul_eq_mul]

omit [DecidableEq ι] in
theorem placed_mem [CharZero K] (g : M → ∀ i, I i) (f : M ↪ Fin n)
    {W : Submodule K ((∀ i, Content (p i)) → K)} (h : distinct p z K g ∈ W) :
    average p (placed p z K g f) ∈ W := by
  have : Nonempty (M ↪ Fin n) := ⟨f⟩
  have h' := W.smul_mem (Fintype.card (Perm (Fin n)) : K) h
  rw [Nat.cast_smul_eq_nsmul,← symmetrize_placed p z g f,← Nat.cast_smul_eq_nsmul K] at h'
  exact (W.smul_mem_iff (show (Fintype.card (M ↪ Fin n) : K) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)).mp h'

omit [DecidableEq ι] in
theorem distinct_invariant (g : M → ∀ i, I i) : contentInvariant p (distinct p z K g) := by
  intro σ x
  let E : Perm (M ↪ Fin n) := ⟨fun e => e.trans σ.toEmbedding,fun e => e.trans σ.symm.toEmbedding,
    fun e => Function.Embedding.ext (by intro; simp),
    fun e => Function.Embedding.ext (by intro; simp)⟩
  simp only [distinct,Finset.sum_apply]
  exact Fintype.sum_equiv E _ _ fun _ => rfl

omit [DecidableEq ι] in
theorem distinct_of_incidence [CharZero K] (W : Submodule K ((∀ i, Content (p i)) → K))
    {u : ℕ} (hw : ∀ (B : Type) [Fintype B], Fintype.card B ≤ u →
      ∀ g : B → ∀ i, I i, incidence p z K g ∈ W)
    {M : Type} [Fintype M] (hM : Fintype.card M ≤ u) (g : M → ∀ i, I i) : distinct p z K g ∈ W := by
  have hc : (Fintype.card (Perm (Fin n)) : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : average p (incidence p z K g) ∈ W := by
    rw [stable_sum _ _ (incidence_invariant p z g)]
    exact W.smul_mem _ (hw M hM g)
  rw [incidence_split,map_add,map_sum,stable_sum _ _ (distinct_invariant p z g)] at hi
  refine (W.smul_mem_iff hc).mp ((W.add_mem_iff_left ?_).mp hi)
  refine W.sum_mem fun f _ => ?_
  split_ifs with hf
  · let s := Finset.univ.image f.val
    have hlt : Fintype.card s < Fintype.card M := by
      rw [Fintype.card_coe,← Finset.card_univ (α := M)]
      apply lt_of_le_of_ne Finset.card_image_le
      exact fun he => f.property (Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp he))
    rw [merge_positions p z g hf]
    let e : s ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
    exact placed_mem p z _ e (distinct_of_incidence W hw (hlt.le.trans hM)
      (fun a : s => merged z g f.val a.val))
  rw [map_zero]
  exact W.zero_mem
termination_by Fintype.card M
decreasing_by exact hlt

theorem incidence_span [CharZero K] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (W : Submodule K ((∀ i, Content (p i)) → K))
    {r : ℕ} (hw : ∀ (B : Type) [Fintype B], Fintype.card B ≤ ∑ i, 4 * Fintype.card (I i) * r →
      ∀ g : B → ∀ i, I i, incidence p z K g ∈ W)
    {X : (∀ i, Content (p i)) → K} (h : contentInvariant p X) (hr : asymptoticRank X < 2^r) :
    X ∈ W :=
  orbit p z W (fun s hs g => distinct_of_incidence p z W hw
    (by rwa [Fintype.card_coe]) g) h (locality h hr)

end Requests
end InvariantTensorRank
