module

public import InvariantTensorRank.LogRanks

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word
open scoped Classical
universe v

variable {ι Γ Q : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype Γ] [DecidableEq Γ] [Fintype Q]

/-- Both ends of the finite-width estimate, including one-point alphabets
and the empty product of edges. -/
theorem graph_bounds (K : Type*) [Field K] (d : Q) (w : Γ → ι → Prop) (m : Γ → ℕ)
    (h : ∀ (j : Tickets m) i, ∃ k, w j.1 k ∧ k ≠ i) :
    let G := broadcast d (fun j : Tickets m => w j.1) K
    (Fintype.card Q : ℝ) ^ (2 * (∑ j, (m j : ℝ)) / Fintype.card ι) ≤ asymptoticRank G ∧
      asymptoticRank G ≤ rank G ∧ rank G ≤ (Fintype.card Q)^(∑ j, m j) := by
  refine ⟨?_,asymptotic_le_rank _,?_⟩
  · have hk : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (asymptotic_nonneg _)
      (Fintype.card_pos (α := ι)).ne').mp
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),div_mul_cancel₀ _ hk]
    have h₀ := broadcast_volume_double K d (fun j : Tickets m => w j.1) h
    rw [ticket_count,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,mul_comm] at h₀
    exact h₀
  · simpa only [ticket_count] using! broadcast_upper K d (fun j : Tickets m => w j.1)

/-- Fix only the characteristic before choosing a uniform dyadic comparison. -/
theorem graph_characteristic (ι Γ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype Γ] [DecidableEq Γ] {r : ℕ} (hr : r = 0 ∨ r.Prime) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharP K r] (w : Γ → ι → Prop)
      (m : Γ → ℕ) (t : ℕ), (rank (graph K w m t) : ℝ) ≤
        C * (2 ^ η) ^ ((∑ j, m j) * t) * asymptoticRank (graph K w m t) := by
  obtain ⟨F,hF,hK⟩ := common_base.{v} hr
  obtain ⟨C,hC,h⟩ := fixed_graph_control.{v} F ι Γ hη
  refine ⟨C,hC,fun K _ _ => ?_⟩
  let := (hK K).some
  exact h K

variable {K : Type*} [Field K] {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K} {u : ℕ}

omit [∀ i, Nonempty (I i)] in
/-- The same chunk bound holds for the labelled counts in every characteristic. -/
theorem labelled_chunks (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (K : Type*) [Field K]
    (m : (∀ i, I i) → ℕ) (h : shared z (M := Tickets m) Sigma.fst)
    (d : Q) {H : ℕ} (hn : n ≤ H * Fintype.card Q) :
    let L := (2:ℝ) ^ (Fintype.card (∀ i, I i) * H + ∑ j, m j)
    (rank (diagram p z K m) : ℝ) ≤ L * rank (sharing d z K m) ∧
      asymptoticRank (diagram p z K m) ≤ L * asymptoticRank (sharing d z K m) := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin H × Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  rw [diagram_eq_factor p z K m h]
  refine ⟨(Nat.cast_le.mpr (rank_smul _ _)).trans ?_, (asymptotic_smul _ _).trans ?_⟩
  · simpa only [Fintype.card_fin] using unlabelled_rank (K := K) e p z m h d
  · simpa only [Fintype.card_fin] using unlabelled_asymptotic (K := K) p z m h d e

/-- The ordinary and asymptotic maxima can be witnessed by different terms. -/
theorem unlabelled_maxima (d : Q) (hz : regular p z) (hs : supportBound p z s c u)
    (hne : s.Nonempty) (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hlo : widthCost I * u * Fintype.card Q ≤ n)
    (hhi : n ≤ (2 * widthCost I * u) * Fintype.card Q) :
    let G := sharing d z K
    let L := (2:ℝ) ^ (cost (Fintype.card (∀ i, I i)) (widthCost I) * u)
    ∃ m ∈ s, ∃ b ∈ s, (∀ a ∈ s, rank (G a) ≤ rank (G m)) ∧
      (∀ a ∈ s, asymptoticRank (G a) ≤ asymptoticRank (G b)) ∧
      rank (G m) ≤ rank X ∧ (rank X : ℝ) ≤ L * rank (G m) ∧
      asymptoticRank (G b) ≤ asymptoticRank X ∧ asymptoticRank X ≤ L * asymptoticRank (G b) := by
  have hn := width_legs I hlo
  obtain ⟨m,hm,hmax,h₁,h₂⟩ := unlabelled_rank_envelope d hz hs hne hx hn hhi
  obtain ⟨b,hb,hb'⟩ := Finset.exists_max_image s (fun a => asymptoticRank (sharing d z K a)) hne
  exact ⟨m,hm,b,hb,hmax,hb',h₁,h₂,unlabelled_asymptotic_envelope d hz hs hb hb' hx hn hhi⟩

/-- Dyadic comparison under the length hypotheses alone. The maximum refers
to the binary rates, even for width one. -/
theorem profile_characteristic (I : ι → Type)
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {r : ℕ} (hr : r = 0 ∨ r.Prime) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharP K r] (n : ℕ)
      (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
      (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K)
      (X : (∀ i, Content (p i)) → K) (u t : ℕ),
      regular p z → supportBound p z s c u → s.Nonempty →
      X = (∑ a ∈ s, c a • unlabelled p z K a) →
      widthCost I * u * 2^t ≤ n → n ≤ (2*widthCost I*u) * 2^t →
      let L := (2:ℝ) ^ (cost (Fintype.card (∀ i, I i)) (widthCost I) * u)
      ∃ m ∈ s, (∀ a ∈ s, rate z K a ≤ rate z K m) ∧ rate z K m ^ t ≤ asymptoticRank X ∧
        asymptoticRank X ≤ L * rate z K m ^ t ∧
        (rank X : ℝ) ≤ L * (C * (2 ^ η) ^ (u*t) * rate z K m ^ t) := by
  obtain ⟨F,hF,hK⟩ := common_base.{v} hr
  obtain ⟨C,hC,h⟩ := unlabelled_profile.{v} F I hη
  refine ⟨C,hC,fun K _ _ n p z s c X u t hz hs hne hx hlo hhi => ?_⟩
  let := (hK K).some
  exact h K n p z s c X u (widthCost I) t hz hs hne hx (width_legs I hlo) hhi

end Requests
end InvariantTensorRank
