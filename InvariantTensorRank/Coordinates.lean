module

public import InvariantTensorRank.Interleave

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
variable {K : Type*} [Field K] [CharZero K]

/-- The same rational linear forms give the coefficients at every threshold.
The index in the statement of Theorem 1.1 is j.val + 1. -/
theorem prefix_coordinates {B : OrderedBasis I} {q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {X : (∀ i, I i) → K} (h : nearPrefix B q δ X) (u : ℝ) (hu : asymptoticRank X ≤ u) :
    let b := (q:ℝ) * u ^ (1 + δ)
    X ∈ rationalSpan K (initial B ⌊b⌋₊) ∧
    X = (∑ j, readCoord B j X • (algebraMap ℚ K ∘ B j)) ∧
    ∀ j : Fin (Fintype.card (∀ i, I i)), b < (j.val:ℝ)+1 → readCoord B j X = 0 := by
  obtain ⟨m,hx,_,hc⟩ := h
  have h₁ := hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (asymptotic_nonneg X) hu (by positivity)) (Nat.cast_nonneg q))
  have hle := Nat.le_floor h₁
  refine ⟨rationalSpan_mono K (Finset.image_mono B (Finset.monotone_filter_right _
    (fun _ _ hh => hh.trans_le hle))) hx,(ordered_transfer B K).2 X,fun j hj => ?_⟩
  apply readCoord_tail B hx
  exact Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ) |>.mp (by rw [Nat.cast_succ]; exact h₁.trans_lt hj))

end InvariantTensorRank
