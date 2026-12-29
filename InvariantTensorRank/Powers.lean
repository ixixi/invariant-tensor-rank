module

public import InvariantTensorRank.Power

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word
universe u

theorem uniform_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      ∀ T : (∀ i, I i) → K, (rank (power T N) : ℝ) ^ ((N:ℝ)⁻¹) ≤
        2 ^ ε * asymptoticRank T := by
  obtain ⟨l,hl⟩ := uniform.{u} I hε
  refine ⟨l+1, fun K _ _ N hN T => ?_⟩
  have hpos : N ≠ 0 := by omega
  have h := hl K N (by omega) (power T N)
    (fun σ x => Equiv.prod_comp σ (fun j => T fun i => x i j))
  rw [asymptotic_power, Real.rpow_mul_natCast (by norm_num), ← mul_pow] at h
  have := asymptotic_nonneg T
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hpos).mp
  rwa [Real.rpow_inv_natCast_pow (by positivity) hpos]

end InvariantTensorRank
