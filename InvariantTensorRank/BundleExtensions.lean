module

public import InvariantTensorRank.Product
public import InvariantTensorRank.Power

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor
universe v
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {K : Type*} [Field K] {I : J → ι → Type*} [∀ j i, Fintype (I j i)]

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] [∀ j i, Fintype (I j i)] in
theorem bundle_invariant (X : ∀ j, (∀ i, I j i) → K) (n : J → ℕ) :
    productInvariant (bundle X n) := by
  intro σ x
  exact Finset.prod_congr rfl fun j _ => Equiv.prod_comp (σ j) (fun b => X j fun i => x i j b)

theorem bundle_by_permutations (I : J → ι → Type*) [∀ j i, Fintype (I j i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharZero K]
      (X : ∀ j, (∀ i, I j i) → K) (n : J → ℕ),
      (rank (bundle X n) : ℝ) ≤ C * (2 ^ ε) ^ (∑ j, n j) * asymptoticRank (bundle X n) := by
  obtain ⟨C,hC,h⟩ := product_control.{v} I hε
  exact ⟨C,hC,fun K _ _ X n => h K n _ (bundle_invariant X n)⟩

/-- The same multiplicity estimate works for all extensions of the base field. -/
theorem fixed_bundle_extensions (X : ∀ j, (∀ i, I j i) → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type v) [Field E] [Algebra K E] (n : J → ℕ),
      let Y := bundle (fun j => algebraMap K E ∘ X j) n
      (rank Y : ℝ) ≤ C * (2 ^ ε) ^ (∑ j, n j) * asymptoticRank Y := by
  obtain ⟨C,hC,h⟩ := fixed_bundle X hε
  refine ⟨C,hC,fun E _ _ n => ?_⟩
  have he : bundle (fun j => algebraMap K E ∘ X j) n = algebraMap K E ∘ bundle X n := by
    funext x
    simp only [bundle,power,Function.comp_apply,map_prod]
  dsimp only
  rw [he,arbitrary_extension]
  exact (Nat.cast_le.mpr (rank_extend _ _)).trans (h n)

end InvariantTensorRank
