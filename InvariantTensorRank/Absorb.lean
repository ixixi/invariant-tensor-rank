module

public import InvariantTensorRank.Uniform

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests

theorem absorb {ε η C A : ℝ} {k L u t : ℕ}
    (hη : 0 < η) (he : k * (η+η) = ε) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hu : 0 < u) (ht : (2 : ℝ)^L * C ≤ (2 ^ η)^t)
    (hg : (2 : ℝ)^(u*t) ≤ A^k) :
    (2 : ℝ)^(L*u) * C * (2 ^ η)^(u*t) * A ≤ A^(1+ε) := by
  have ha : 0 < A := by linarith
  have h1 : (2 : ℝ)^(L*u) * C ≤ (2 ^ η)^(u*t) := by
    rw [pow_mul,Nat.mul_comm u,pow_mul]
    refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hC hu.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  rw [Real.rpow_add ha,Real.rpow_one,mul_comm A]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_) ha.le
  have h2 := Real.rpow_le_rpow (by positivity) hg hη.le
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)] at h2
  refine (mul_self_le_mul_self (by positivity) h2).trans_eq ?_
  rw [← Real.rpow_add (by positivity),← Real.rpow_natCast_mul ha.le,he]

theorem choose_width {B N u T : ℕ} (hb : 0 < B) (hu : 0 < u) (hn : B*u*2^T ≤ N) :
    ∃ t : ℕ, T ≤ t ∧ B*u*2^t ≤ N ∧ N ≤ (2*B*u)*2^t := by
  have h : 2^T ≤ N / (B*u) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  obtain ⟨t,ht,hs⟩ := exists_nat_pow_near ((Nat.one_le_two_pow (n := T)).trans h)
    (show (1 : ℕ) < 2 by decide)
  have ht' : T ≤ t := by
    by_contra! hT
    exact hs.not_ge ((Nat.pow_le_pow_right (by decide) hT).trans h)
  refine ⟨t,ht',?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp ht
  have h' := (Nat.div_lt_iff_lt_mul (show 0 < B*u by positivity)).mp hs
  exact h'.le.trans_eq (by rw [pow_succ]; ring)

theorem dense_threshold {B N r : ℕ} (hb : 0 < B) (hn : B ≤ N) (hr : N < B*(r+1)) :
    (↑(2*B : ℕ) : ℝ)⁻¹ * N ≤ (r : ℝ) := by
  have h : 0 < r := by by_contra! h'; simp [Nat.eq_zero_of_le_zero h',not_lt.mpr hn] at hr
  have h' : N ≤ 2*B*r := by
    refine hr.le.trans ?_
    rw [mul_comm 2 B,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h'

end Requests
end InvariantTensorRank
