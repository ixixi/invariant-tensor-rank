module

public import InvariantTensorRank.FiniteRates

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Real

/-- Convert simultaneous finite bounds on both ranks to logarithmic errors.
Here x is the ratio of the word length to the largest support length. -/
theorem log_errors {u t L : ℕ} {x b A α R η C : ℝ}
    (hb : 1 ≤ b) (hx : (2:ℝ)^t ≤ x) (hx' : x ≤ b * 2^t)
    (hA : 1 ≤ A) (hA' : A ≤ 2^u) (hη : 0 < η) (hC : 1 ≤ C)
    (hl : A^t ≤ α) (hr : α ≤ R)
    (ha : α ≤ 2^(L*u) * A^t)
    (hu : R ≤ 2^(L*u) * (C * ((2:ℝ)^η)^(u*t) * A^t)) :
    let D := (L:ℝ) + logb 2 b
    let y := logb 2 A * logb 2 x
    |logb 2 α - y| ≤ D * u ∧
    |logb 2 R - y| ≤ D * u + logb 2 C + η * u * logb 2 x := by
  dsimp only
  have h1 : (1:ℝ) < 2 := by norm_num
  have hh : logb 2 2 = 1 := by simp
  have hA₀ := logb_nonneg h1 hA
  have hA₁ := logb_le_logb_of_le h1 (by positivity) hA'
  have hb₀ := logb_nonneg h1 hb
  have hx₀ := logb_le_logb_of_le h1 (by positivity) hx
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx₁ := logb_le_logb_of_le h1 (by positivity) hx'
  have ha₀ := logb_le_logb_of_le h1 (by positivity) hl
  have hα : 0 < α := lt_of_lt_of_le (by positivity) hl
  have hR : 0 < R := hα.trans_le hr
  have ha₁ := logb_le_logb_of_le h1 hα ha
  have hr₀ := logb_le_logb_of_le h1 hα hr
  have hr₁ := logb_le_logb_of_le h1 hR hu
  rw [logb_pow,hh,mul_one] at hx₀ hA₁
  rw [logb_mul (by positivity) (by positivity),logb_pow,hh,mul_one] at hx₁
  rw [logb_pow] at ha₀
  rw [logb_mul (by positivity) (by positivity),logb_pow,hh,mul_one,logb_pow] at ha₁
  rw [logb_mul (by positivity) (by positivity),logb_pow,hh,mul_one,
      logb_mul (by positivity) (by positivity),logb_pow,
      logb_mul (by positivity) (by positivity),logb_pow,
      logb_rpow (by norm_num) (by norm_num)] at hr₁
  push_cast at ha₁ hr₁
  have h₁ := mul_le_mul_of_nonneg_left hx₀ hA₀
  have h₂ := mul_le_mul_of_nonneg_left hx₁ hA₀
  have h₃ := mul_le_mul_of_nonneg_right hA₁ hb₀
  have h₄ := mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ η * u by positivity)
  have h₅ := logb_nonneg h1 hC
  have h₆ : 0 ≤ (L:ℝ)*u := by positivity
  have h₇ : 0 ≤ logb 2 b * u := by positivity
  have h₈ : 0 ≤ η * u * t := by positivity
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- With η = ε/2 the logarithmic relative error is at most ε past a single cutoff. -/
theorem log_cutoff {D c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ l : ℝ, ∀ u x y : ℝ, 1 ≤ u → l ≤ x →
      |y| ≤ D * u + c + ε / 2 * u * x → |y| ≤ ε * u * x := by
  refine ⟨(D+c)/(ε/2),fun u x y hu hx hy => hy.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hx) (show 0 ≤ u by linarith)
  linarith [mul_le_mul_of_nonneg_left hu hc]

end Requests
end InvariantTensorRank
