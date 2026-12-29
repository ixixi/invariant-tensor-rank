module

public import InvariantTensorRank.LogScale
public import InvariantTensorRank.Exponent
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Real
open scoped Classical
universe v

/-- The base field is chosen once, before the extension field or tensor. -/
theorem common_base {r : ℕ} (hr : r = 0 ∨ r.Prime) :
    ∃ (F : Type) (_ : Field F), ∀ (K : Type v) [Field K] [CharP K r],
      Nonempty (Algebra F K) := by
  rcases hr with rfl | hp
  · refine ⟨ℚ,inferInstance,fun K _ _ => ?_⟩
    let := CharP.charP_to_charZero K
    exact ⟨inferInstance⟩
  · let : Fact r.Prime := ⟨hp⟩
    exact ⟨ZMod r,inferInstance,fun K _ _ =>
      ⟨(ZMod.castHom (dvd_refl r) K).toAlgebra⟩⟩

/-- Maximal admissible dyadic width, with the strict upper endpoint. -/
theorem largest_width {B n u T : ℕ} (hb : 0 < B) (hu : 0 < u) (hn : B*u*2^T ≤ n) :
    ∃ t : ℕ, T ≤ t ∧ B*u*2^t ≤ n ∧ n < (2*B*u)*2^t ∧
      ∀ j : ℕ, B*u*2^j ≤ n → j ≤ t := by
  have h : 2^T ≤ n / (B*u) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  obtain ⟨t,ht,hs⟩ := exists_nat_pow_near ((Nat.one_le_two_pow (n := T)).trans h)
    (show (1 : ℕ) < 2 by decide)
  have hm (j : ℕ) (hj : B*u*2^j ≤ n) : j ≤ t := by
    by_contra! h'
    exact hs.not_ge ((Nat.pow_le_pow_right (by decide) h').trans
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])))
  refine ⟨t,hm T hn,?_,?_,hm⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp ht
  have h' := (Nat.div_lt_iff_lt_mul (show 0 < B*u by positivity)).mp hs
  exact h'.trans_eq (by rw [pow_succ]; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] [Nonempty ι] in
def widthCost : ℕ := 2^Fintype.card ι * ∑ i, Fintype.card (I i)

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] in
theorem widthCost_pos : 0 < widthCost I := by
  unfold widthCost
  have : 0 < ∑ i, Fintype.card (I i) := Fintype.card_pos.trans_le
    (Finset.single_le_sum (f := fun i => Fintype.card (I i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Classical.arbitrary ι)))
  positivity

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] [Nonempty ι] in
theorem width_legs {n u q : ℕ} (hn : widthCost I * u * q ≤ n) (i : ι) :
    u * (q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n := by
  have hd := Finset.single_le_sum (f := fun i => Fintype.card (I i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine le_trans (b := (2^Fintype.card ι * Fintype.card (I i))*u*q)
    (by apply le_of_eq; ring) ?_
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hd))).trans hn

/-- Corollary on leading terms. The same constant handles every field of the
given characteristic, all widths (including one) and all supplied expansions. -/
theorem unlabelled_log {r : ℕ} (hr : r = 0 ∨ r.Prime) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharP K r] (n : ℕ)
      (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
      (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K)
      (X : (∀ i, Content (p i)) → K) (u : ℕ),
      regular p z → supportBound p z s c u → (∃ a ∈ s, (∑ j, a j) = u) →
      X = (∑ a ∈ s, c a • unlabelled p z K a) → 0 < u → widthCost I * u ≤ n →
      let B := widthCost I
      let D := (cost (Fintype.card (∀ i, I i)) B : ℝ) + logb 2 (2*B)
      let x := logb 2 ((n:ℝ)/u)
      ∃ t : ℕ, B*u*2^t ≤ n ∧ n < (2*B*u)*2^t ∧
        (∀ j : ℕ, B*u*2^j ≤ n → j ≤ t) ∧
        ∃ m ∈ s, (∀ a ∈ s, rate z K a ≤ rate z K m) ∧
          let β := logb 2 (rate z K m)
          2*(u:ℝ)/Fintype.card ι ≤ β ∧ β ≤ u ∧
          |logb 2 (asymptoticRank X) - β*x| ≤ D * u ∧
          |logb 2 (rank X) - β*x| ≤ D * u + logb 2 C + η * u * x := by
  obtain ⟨F,hF,hK⟩ := common_base.{v} hr
  obtain ⟨C,hC,hg⟩ := unlabelled_profile.{v} F I hη
  refine ⟨C,hC,fun K _ _ n p z s c X u hz hs hmax hx hu hn => ?_⟩
  let := (hK K).some
  obtain ⟨a,ha,ha'⟩ := hmax
  let B := widthCost I
  have hb : 0 < B := widthCost_pos I
  obtain ⟨t,_,hlo,hhi,hmax⟩ := largest_width (T := 0) hb hu (by simpa using hn)
  obtain ⟨m,hm,hM,hl,ha₁,hr₁⟩ := hg K n p z s c X u B t hz hs ⟨a,ha⟩ hx
    (width_legs I hlo) hhi.le
  refine ⟨t,hlo,hhi,hmax,m,hm,hM,?_⟩
  have h₁ : (1:ℝ) < 2 := by norm_num
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hb'' : (1:ℝ) ≤ 2*B := by linarith
  have hlo' : (2:ℝ)^t ≤ (n:ℝ)/u := by
    rw [le_div_iff₀ (by positivity)]
    have : u * 2^t ≤ n := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left u hb)).trans hlo
    rw [mul_comm]
    exact_mod_cast this
  have hhi' : (n:ℝ)/u ≤ 2*(B:ℝ)*2^t := by
    rw [div_le_iff₀ (by positivity),mul_right_comm]
    exact_mod_cast hhi.le
  obtain ⟨hA,hA',_⟩ := rate_bounds K (hs _ hm).1.2.1
  have hU := hA'.trans (pow_le_pow_right₀ h₁.le (hs _ hm).1.1)
  have hpos : 0 < rate z K m := zero_lt_one.trans_le hA
  have hlow := (rate_bounds K (hs _ ha).1.2.1).2.2.trans
    (pow_le_pow_left₀ (zero_le_one.trans (rate_bounds K (hs _ ha).1.2.1).1) (hM _ ha) _)
  rw [ha'] at hlow
  have hb₁ := logb_le_logb_of_le h₁ (by positivity) hlow
  have hb₂ := logb_le_logb_of_le h₁ hpos hU
  rw [logb_pow,logb_pow] at hb₁
  rw [logb_pow] at hb₂
  simp only [logb_self_eq_one h₁,
    mul_one,Nat.cast_mul,Nat.cast_ofNat] at hb₁ hb₂
  refine ⟨?_,hb₂,log_errors hb'' hlo' hhi' hA hU hη hC hl (asymptotic_le_rank X) ha₁ hr₁⟩
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (mul_comm _ _)) (hb₁.trans_eq (mul_comm _ _))

/-- Explicit epsilon cutoff, in terms of the two constants in the finite bounds. -/
theorem unlabelled_cutoff {r : ℕ} (hr : r = 0 ∨ r.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharP K r] (n : ℕ)
      (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
      (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K)
      (X : (∀ i, Content (p i)) → K) (u : ℕ),
      regular p z → supportBound p z s c u → (∃ a ∈ s, (∑ j, a j) = u) →
      X = (∑ a ∈ s, c a • unlabelled p z K a) → 0 < u → widthCost I * u ≤ n →
      let B := widthCost I
      let D := (cost (Fintype.card (∀ i, I i)) B : ℝ) + logb 2 (2*B)
      let x := logb 2 ((n:ℝ)/u)
      2*(D + logb 2 C)/ε ≤ x →
      ∀ m ∈ s, (∀ a ∈ s, rate z K a ≤ rate z K m) →
        let β := logb 2 (rate z K m)
        |logb 2 (asymptoticRank X) - β*x| ≤ D * u ∧
        |logb 2 (rank X) - β*x| ≤ ε * u * x := by
  obtain ⟨C,hC,h⟩ := unlabelled_log.{v} I hr (show 0 < ε/2 by positivity)
  refine ⟨C,hC,fun K _ _ n p z s c X u hz hs hmax hx hu hn hcut m hm hM => ?_⟩
  obtain ⟨_,_,_,_,a,ha,hA,_,_,hl,hr'⟩ := h K n p z s c X u hz hs hmax hx hu hn
  rw [le_antisymm (hA _ hm) (hM _ ha)]
  refine ⟨hl,hr'.trans ?_⟩
  have h₁ : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hcut)
    (show 0 ≤ (u:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁ (logb_nonneg (by norm_num : (1:ℝ) < 2) hC)]

end Requests
end InvariantTensorRank
