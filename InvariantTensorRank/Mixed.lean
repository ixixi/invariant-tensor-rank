module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Packing repeated blocks in a finite alphabet of tensor factors. -/

namespace InvariantTensorRank

/-- A block repeated `l / M` times fits inside every inventory entry.
The sum of the residual multiplicities is bounded uniformly in the inventory. -/
theorem mixed_rounding {ι : Type*} [Fintype ι] (n : ι → ℕ) {M l : ℕ}
    (hM : 0 < M) (hl : 0 < l) (h : ∑ i, n i = l) :
    let v := fun i => M * n i / l
    let p := l / M
    (∀ i, p * v i ≤ n i) ∧
      M * ∑ i, (n i - p * v i) ≤ Fintype.card ι * l + M ^ 2 := by
  let v := fun i => M * n i / l
  let p := l / M
  have hpl : M * p ≤ l := Nat.mul_div_le _ _
  have hpt : l < M * (p + 1) := Nat.lt_mul_div_succ _ hM
  have hv (i) : l * v i ≤ M * n i := Nat.mul_div_le _ _
  have hfit (i) : p * v i ≤ n i := by
    apply Nat.le_of_mul_le_mul_left _ hM
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hpl).trans (hv i)
  refine ⟨hfit, ?_⟩
  have hvsum : ∑ i, v i ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hl
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hv i).trans ?_
    rw [← Finset.mul_sum, h, mul_comm]
  have rem (i) : M * (n i - p * v i) ≤ l + M * v i := by
    have hi : M * n i < l * (v i + 1) := Nat.lt_mul_div_succ _ hl
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith [Nat.mul_le_mul_right (v i) hpt.le])
  change M * ∑ i, (n i - p * v i) ≤ _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => rem i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Finset.mul_sum, sq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hvsum) _

end InvariantTensorRank
