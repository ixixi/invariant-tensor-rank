module

public import InvariantTensorRank.AllLengths
public import InvariantTensorRank.Interleave
public import InvariantTensorRank.Powers

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word
open scoped Classical
universe u

namespace Block
variable {ι K : Type*} {I : ι → Type*} {m n h : ℕ}

theorem unique_coords {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X) :
    ∃! p, lift (m := m) (h := h) p = group X := by
  refine ⟨coords X,lift_coords hX,fun p hp => ?_⟩
  funext w
  exact (lift_read p w).symm.trans (congrFun hp _)

theorem lift_permutations (p : (Fin m → Sym (∀ i, I i) h) → K)
    (hs : ∀ (σ : Equiv.Perm (Fin m)) w, p (w ∘ σ) = p w)
    (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin h))
    (x : ∀ i, Fin m → Fin h → I i) :
    lift p (fun i j k => x i (σ j) (τ j k)) = lift p x := by
  refine Eq.trans ?_ (hs σ (fun j => letter (fun i => x i j)))
  exact congrArg p (funext fun j => profile_perm (fun k i => x i (σ j) k) (τ j))

variable [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]

theorem fixWord_bounds (p : (Fin (m+n) → Sym (∀ i, I i) h) → K)
    (w : Fin n → Sym (∀ i, I i) h) :
    rank (lift (fixWord p w)) ≤ rank (lift p) ∧
      asymptoticRank (lift (fixWord p w)) ≤ asymptoticRank (lift p) := by
  rw [lift_fixWord]
  exact ⟨rank_slice _ _,asymptotic_slice _ _⟩

theorem coords_bounds {X : (∀ i, Fin ((m+n)*h) → I i) → K} (hX : Invariant X)
    (w : Fin n → Sym (∀ i, I i) h) :
    rank (lift (fixWord (coords X) w)) ≤ rank X ∧
      asymptoticRank (lift (fixWord (coords X) w)) ≤ asymptoticRank X := by
  obtain ⟨hr,ha⟩ := fixWord_bounds (coords X) w
  exact ⟨hr.trans_eq (rank_lift_coords hX),ha.trans (asymptotic_lift_coords hX)⟩

end Block

variable {ι K : Type*} {I : ι → Type*} [Field K]

theorem invariant_power_sum {J : Type*} (s : Finset J) (c : J → K)
    (X : J → (∀ i, I i) → K) (n : ℕ) :
    Invariant (∑ j ∈ s, c j • power (X j) n) := by
  intro σ x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·)
    (Equiv.prod_comp σ fun b => X j fun i => x i b)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]

/-- A single starting length, chosen from the all-length generator bound,
works for both the comparison and the root estimate. -/
theorem uniform_and_powers (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      (∀ X : (∀ i, Fin N → I i) → K, Invariant X →
        (rank X : ℝ) ≤ 2 ^ (ε * N) * asymptoticRank X) ∧
      ∀ T : (∀ i, I i) → K, (rank (power T N) : ℝ) ^ ((N:ℝ)⁻¹) ≤
        2 ^ ε * asymptoticRank T := by
  obtain ⟨c,hc,h⟩ := all_lengths.{u} I
  obtain ⟨k,hk⟩ := h (ε/2) (by positivity)
  obtain ⟨l,hl⟩ := profile_small I (show 0 < ε/2 by positivity)
  refine ⟨1+max k l,by omega,fun K _ _ N hN => ?_⟩
  have hu (X : (∀ i, Fin N → I i) → K) (hX : Invariant X) :
      (rank X : ℝ) ≤ 2 ^ (ε * N) * asymptoticRank X := by
    by_cases hz : X = 0
    · rw [(Tensor.rank_zero_iff _).mpr hz,Nat.cast_zero]
      exact mul_nonneg (by positivity) (asymptotic_nonneg X)
    obtain ⟨S,hS,h1,hs⟩ := (hc N).2 _ (one_le_asymptotic hz)
    refine (Nat.cast_le.mpr (rank_in_span K S h1 (hs K X hX le_rfl))).trans (hS.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (asymptotic_nonneg X)
    refine (mul_le_mul (hl N (by omega)) (hk N (by omega)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  refine ⟨hu,fun T => ?_⟩
  have hpos : N ≠ 0 := by omega
  have he := hu (power T N) (fun σ x => Equiv.prod_comp σ (fun j => T fun i => x i j))
  rw [asymptotic_power, Real.rpow_mul_natCast (by norm_num), ← mul_pow] at he
  have := asymptotic_nonneg T
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hpos).mp
  rwa [Real.rpow_inv_natCast_pow (by positivity) hpos]

theorem content_indicators {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {n : ℕ}
    (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) :
    let f := fun q : ∀ i, Sym (I i) n => pad q (fun _ => (1:K))
    Invariant (f p) ∧ rank (f p) = 1 ∧ asymptoticRank (f p) = 1 ∧
      ∀ q ≠ p, ∀ y, f p y ≠ 0 → f q y = 0 := by
  let f := fun q : ∀ i, Sym (I i) n => pad q (fun _ => (1:K))
  have h0 : f p ≠ 0 := by
    intro h
    simpa [f,pad_apply,profile_rep] using congrFun h (fun i => rep (p i))
  have hu : rank (f p) ≤ 1 := by
    unfold f
    rw [(pad_ranks _ _).1]
    exact rank_le ⟨fun _ => 1,fun _ _ _ => 1,fun _ => by simp⟩
  have ha := one_le_asymptotic h0
  refine ⟨pad_invariant p (fun _ _ => rfl),le_antisymm hu
    (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp h0)),
    le_antisymm ((asymptotic_le_rank _).trans (by exact_mod_cast hu)) ha,fun q hq y hy => ?_⟩
  dsimp only at hy ⊢
  rw [pad_apply] at hy ⊢
  split_ifs at hy with hp
  · exact dite_eq_right (fun he => hq (he.symm.trans hp))
  contradiction

end InvariantTensorRank
