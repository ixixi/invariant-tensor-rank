module

public import InvariantTensorRank.Relative

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word Requests
open scoped Classical

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable [∀ i, Nonempty (I i)] {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}

/-- At width one every supported term still gives a nonzero restriction. -/
theorem short_independent (K : Type*) [Field K] [CharZero K] (hz : regular p z)
    {u : ℕ} (hn : ∀ i, u * 2^Fintype.card ι * Fintype.card (I i) ≤ n) :
    LinearIndepOn K (diagram p z K) {m | eligible p z u m} := by
  rw [linearIndepOn_iff']
  intro s c hs hx m hm
  by_contra hne
  let t := s.filter fun a => c a ≠ 0
  have ht : supportBound p z t c u := fun a ha =>
    ⟨hs (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have h0 : (0 : (∀ i, Content (p i)) → K) = ∑ a ∈ t, c a • diagram p z K a := by
    unfold t
    rw [Finset.sum_filter]
    refine hx.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : c a = 0 <;> simp [h]
  have h := extraction (t := 0) hz ht h0 (by simpa using hn) (Finset.mem_filter.mpr ⟨hm,hne⟩)
  have hb := h.trans (asymptotic_le_rank _)
  rw [(rank_zero_iff _).mpr rfl,Nat.cast_zero] at hb
  have hl := (network_volume K (ht m (Finset.mem_filter.mpr ⟨hm,hne⟩)).1.2.1 0).trans
    (pow_le_pow_left₀ (asymptotic_nonneg _) hb _)
  rw [zero_pow Fintype.card_pos.ne'] at hl
  norm_num at hl

/-- Uniform escape of nonconstant inputs from every bounded sublevel. -/
theorem bounded_constant (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (r : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (p : ∀ i, Sym (I i) N)
      (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
      contentInvariant p X → asymptoticRank X < 2^r → ∃ a : K, X = fun _ => a := by
  let u := ∑ i, 4 * Fintype.card (I i) * r
  let k := Fintype.card ι
  let t := r*k
  refine ⟨∑ i, u * (2^t * 2^k) * Fintype.card (I i),fun N hN p K _ _ X hX hr => ?_⟩
  obtain ⟨z,hz⟩ := frequent p
  obtain ⟨s,c,hs,hx⟩ := expansion p z hX hr
  have ht : supportBound p z s c u := hs
  have hn (i : ι) : u * (2^t * 2^k) * Fintype.card (I i) ≤ N :=
    (Finset.single_le_sum (f := fun i => u * (2^t * 2^k) * Fintype.card (I i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hN
  have hempty (m) (hm : m ∈ s) : ∑ a, m a = 0 := by
    by_contra hpos
    have hy := extraction (t := t) hz ht hx hn hm
    have h1 := (network_volume K (hs m hm).1.2.1 t).trans
      (pow_le_pow_left₀ (asymptotic_nonneg _) hy k)
    have h2 := pow_lt_pow_left₀ hr (asymptotic_nonneg X) (show k ≠ 0 from Fintype.card_pos.ne')
    rw [← pow_mul] at h2
    exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show t ≤ (∑ a, m a) * t from Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hpos))))
      (h1.trans_lt h2)
  refine ⟨∑ m ∈ s, c m,?_⟩
  rw [hx]
  funext x
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m hm => by simp [empty_diagram p z K (hempty m hm) x]

end InvariantTensorRank
