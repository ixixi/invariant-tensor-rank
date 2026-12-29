module

public import InvariantTensorRank.UnlabelledProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Γ] [DecidableEq Γ]

/-- Uniform local finiteness over all support maps on a fixed finite set of types.
One type for each vertex subset includes every multihypergraph. -/
theorem finite_rates (ι Γ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype Γ] [DecidableEq Γ] (K : Type*) [Field K] (A : ℝ) :
    Set.Finite {x : ℝ | x ≤ A ∧ ∃ (w : Γ → ι → Prop) (m : Γ → ℕ),
      (∀ (j : Tickets m) (i : ι), ∃ k, w j.1 k ∧ k ≠ i) ∧
      x = Real.logb 2 (asymptoticRank (unitGraph K w m))} := by
  let k := Fintype.card ι
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (((2:ℝ)^A)^k) (show (1:ℝ)<2 by norm_num)
  let f := fun a : (Γ → ι → Prop) × (Γ → Fin (r+1)) =>
    Real.logb 2 (asymptoticRank (unitGraph K a.1 (fun v => (a.2 v).val)))
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨hA,w,m,hm,rfl⟩
  let a := asymptoticRank (unitGraph K w m)
  have ha : 0 ≤ a := asymptotic_nonneg _
  have hv : (2 : ℝ)^((∑ v, m v)*2) ≤ a ^ k := by
    simpa only [unitGraph,ticket_count,Fintype.card_bool,Nat.cast_ofNat]
      using! broadcast_volume_double K false (fun j : Tickets m => w j.1) hm
  have hp : 0 < a := by
    rcases ha.eq_or_lt with he|hp
    · rw [← he,zero_pow (show k ≠ 0 from Fintype.card_pos.ne')] at hv
      exact (not_le_of_gt (by positivity) hv).elim
    exact hp
  have hbound : a ≤ (2:ℝ)^A := (Real.logb_le_iff_le_rpow (by norm_num) hp).mp hA
  have hs : (∑ v, m v)*2 < r := by
    by_contra! hn
    exact (not_le_of_gt hr) ((pow_le_pow_right₀ (by norm_num) hn).trans
      (hv.trans (pow_le_pow_left₀ ha hbound _)))
  have hm' (v : Γ) : m v ≤ r := (Finset.single_le_sum
      (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (by omega)
  exact ⟨(w,fun v => ⟨_,Nat.lt_succ_of_le (hm' v)⟩),rfl⟩

variable {K : Type*} [Field K] {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K} {u : ℕ}

/-- The initially logarithmic expansion is actually bounded in length
when the rank is polynomial and the extraction width reaches a square root. -/
theorem polynomial_support {q D : ℕ} (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hn : ∀ i, u * (q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hq : 1 < q) (hwide : n ≤ q^2)
    (hpoly : asymptoticRank X ≤ (n:ℝ)^D) :
    supportBound p z s c (D*Fintype.card ι) := by
  intro m hm
  refine ⟨⟨?_,(hs m hm).1.2⟩,(hs m hm).2⟩
  let d : Fin q := ⟨0,by omega⟩
  have hlo := (unlabelled_lower d hz hs hx (by simpa using hn) hm).2
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hsq : (n:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast hwide
  have hv := broadcast_volume_double K d (active z (M := Tickets m) Sigma.fst) (hs m hm).1.2.1
  rw [Fintype.card_fin,ticket_count] at hv
  have hle := hv.trans (pow_le_pow_left₀ (asymptotic_nonneg _)
    (hlo.trans (hpoly.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hsq D))) _)
  rw [← pow_mul,← pow_mul] at hle
  by_contra! h
  apply hle.not_gt
  apply pow_lt_pow_right₀ hq'
  omega

theorem square_root_width (D M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r q : ℕ, 1 < q ∧ n ≤ q^2 ∧
      M*r*q ≤ n ∧ (n:ℝ)^D < 2^r := by
  let T := max 4 (2*M*(4*D+1))
  refine ⟨4^T,fun n hn => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (le_trans (show 1 ≤ 4^T from one_le_pow₀ (by decide)) hn) (show (1:ℕ) < 4 by decide)
  have hT : T ≤ j := by
    by_contra! h
    exact hj'.not_ge ((Nat.pow_le_pow_right (by decide) h).trans hn)
  have hj4 : 4 ≤ j := (le_max_left _ _).trans hT
  have hsq : ∀ l : ℕ, 4 ≤ l → l*l ≤ 2^l := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ l hl ih =>
      rw [pow_succ]; nlinarith
  let q := 2^(j+1)
  let r := 2*(j+1)*D + 1
  have hq : n ≤ q^2 := hj'.le.trans_eq (by
    unfold q
    rw [← pow_mul,Nat.mul_comm, pow_mul]; rfl)
  refine ⟨r,q,one_lt_pow₀ (by decide) (by omega),hq,?_,?_⟩
  · have hr : r ≤ (4*D+1)*j := by
      unfold r
      nlinarith
    have he : 2*M*r ≤ 2^j := by
      refine (Nat.mul_le_mul_left _ hr).trans ?_
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right j ((le_max_right _ _).trans hT)).trans (hsq j hj4)
    exact calc
      M*r*q = (2*M*r)*2^j := by unfold q; rw [pow_succ]; ring
      _ ≤ 2^j * 2^j := Nat.mul_le_mul_right _ he
      _ = 4^j := by rw [← mul_pow]; rfl
      _ ≤ n := hj
  have hn' : (n:ℝ) ≤ (2:ℝ)^(2*(j+1)) := by
    exact_mod_cast (hq.trans_eq (by unfold q; rw [← pow_mul,Nat.mul_comm (j+1)]))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' D).trans_lt ?_
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)

universe v

/-- A polynomial sublevel lies in the span of a fixed finite number of request
types, uniformly in the field and prescribed contents. -/
theorem polynomial_expansion
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (K : Type v) [Field K] [CharZero K]
      (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (X : (∀ i, Content (p i)) → K),
      regular p z → contentInvariant p X → asymptoticRank X ≤ (n:ℝ)^D →
      ∃ (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K),
        supportBound p z s c (D*Fintype.card ι) ∧ X = ∑ a ∈ s, c a • unlabelled p z K a := by
  let d := ∑ i, Fintype.card (I i)
  let L := ∑ i, 4 * Fintype.card (I i)
  let M := L * 2^Fintype.card ι * d
  obtain ⟨N,hN⟩ := square_root_width D M
  refine ⟨N,fun n hn K _ _ p z X hz hX hpoly => ?_⟩
  obtain ⟨r,q,hq,hwide,hb,hr⟩ := hN n hn
  obtain ⟨s,c,hs,hx⟩ := expansion p z hX (hpoly.trans_lt hr)
  let c' := fun a : (∀ i, I i) → ℕ => c a * ((∏ v, (a v).factorial : ℕ) : K)
  have hs' : supportBound p z s c' (L*r) := by
    intro a ha
    refine ⟨?_,mul_ne_zero (hs a ha).2
      (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _))⟩
    unfold L
    rw [Finset.sum_mul]
    exact (hs a ha).1
  have hx' : X = ∑ a ∈ s, c' a • unlabelled p z K a := by
    refine hx.trans (Finset.sum_congr rfl fun a ha => ?_)
    rw [diagram_eq_factor p z K a (hs a ha).1.2.1,← mul_smul]
  refine ⟨s,c',polynomial_support hz hs' hx' (fun i => ?_) hq hwide hpoly,hx'⟩
  have hi : Fintype.card (I i) ≤ d :=
    Finset.single_le_sum (f := fun i => Fintype.card (I i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.mul_le_mul_left _ hi).trans (le_trans (le_of_eq (by unfold M; ring)) hb)

end Requests
end InvariantTensorRank
