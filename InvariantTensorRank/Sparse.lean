module

public import InvariantTensorRank.Support

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u t B : ℕ} {C η ε : ℝ}

def cost (G B : ℕ) : ℕ := G + (G * (2*B) + 1)

omit [CharZero K] in
theorem expanded_rank (hη : 0 < η) (hc : 1 ≤ C)
    (h : ∀ (m : (∀ i, I i) → ℕ), (rank (network z K m t) : ℝ) ≤
        C * (2 ^ η) ^ ((∑ j, m j) * t) * asymptoticRank (network z K m t))
    (hs : supportBound p z s c u) (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (he : ∀ a ∈ s, asymptoticRank (network z K a t) ≤ asymptoticRank X)
    (hn : n ≤ (2*B*u)*2^t) :
    (rank X : ℝ) ≤ 2^(cost (Fintype.card (∀ i, I i)) B*u) *
      C * (2^η)^(u*t) * asymptoticRank X := by
  have hA := asymptotic_nonneg X
  have hC : 0 ≤ C := zero_le_one.trans hc
  let G := Fintype.card (∀ i, I i)
  let F := fun a => c a • diagram p z K a
  let D := G * (2*B*u) + u
  let R := C * (2^η)^(u*t) * asymptoticRank X
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin (2*B*u) × Bits t) :=
    Function.Embedding.nonempty_of_card_le (by simp [Bits,hn])
  have hr (a) (ha : a ∈ s) : (rank (F a) : ℝ) ≤ 2^D * R := by
    have hu := (hs a ha).1.1
    have h₁ := diagram_upper (K := K) p z a (hs a ha).1.2.1 (fun _ : Fin t => false) e
    rw [Fintype.card_fin] at h₁
    refine (Nat.cast_le.mpr (rank_smul _ _)).trans (h₁.trans ?_)
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hu _))
      ((h a).trans ?_) (by positivity) (by positivity)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC) (he a ha)
      (asymptotic_nonneg _) (by positivity)
    exact pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hη.le) (Nat.mul_le_mul_right _ hu)
  refine (show (rank X : ℝ) ≤ s.card * (2^D * R) from
    hx.symm ▸ rank_sum_le _ F _ hr).trans ?_
  have hR : 0 ≤ R := by unfold R; positivity
  refine (mul_le_mul_of_nonneg_right (support_card hs) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show G*u + D = cost G B*u by unfold cost D; ring]
  unfold R G
  ring

theorem sparse [∀ i, Nonempty (I i)] {T r : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (he : Fintype.card ι * (η+η) = ε) (hc : 1 ≤ C)
    (h : ∀ (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) (t : ℕ), (rank (network z K m t) : ℝ) ≤
        C * (2 ^ η) ^ ((∑ j, m j) * t) * asymptoticRank (network z K m t))
    (hT : (2 : ℝ)^cost (Fintype.card (∀ i, I i)) B * C ≤ (2^η)^T)
    (hb : 0 < B) (hd : ∀ i, 2^Fintype.card ι * Fintype.card (I i) ≤ B)
    (hn : B * (4 * ∑ i, Fintype.card (I i)) * 2^T * r ≤ n)
    (hX : contentInvariant p X) (h0 : X ≠ 0) (hr : asymptoticRank X < 2^r) :
    (rank X : ℝ) ≤ asymptoticRank X ^ (1+ε) := by
  have hA := one_le_asymptotic h0
  obtain ⟨z,hz⟩ := frequent p
  obtain ⟨s,c,hs,hx⟩ := expansion p z hX hr
  have hs' : s.Nonempty := by
    by_contra! hh
    exact h0 (by simpa [hh] using hx)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun m => ∑ i, m i) hs'
  let u := ∑ i, a i
  have hu : supportBound p z s c u :=
    fun m hm => ⟨⟨hmax _ hm,(hs m hm).1.2⟩,(hs m hm).2⟩
  by_cases hpos : 0 < u
  · have hsmall : u ≤ (4 * ∑ i, Fintype.card (I i)) * r := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact (hs _ ha).1.1
    have hN : B*u*2^T ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)).trans
        (le_trans (le_of_eq (by ring)) hn)
    obtain ⟨t,ht,hlo,hhi⟩ := choose_width hb hpos hN
    have hL (i : ι) : u * (2^t * 2^Fintype.card ι) * Fintype.card (I i) ≤ n := by
      refine le_trans (b := (2^Fintype.card ι * Fintype.card (I i))*u*2^t)
        (by apply le_of_eq; ring) ?_
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd i))).trans hlo
    have hy := fun m hmem => extraction (m := m) hz hu hx hL hmem
    have hv : (2 : ℝ)^(u*t) ≤ asymptoticRank X ^ Fintype.card ι :=
      (network_volume K (hs _ ha).1.2.1 t).trans
        (pow_le_pow_left₀ (asymptotic_nonneg _) (hy _ ha) _)
    exact (expanded_rank hη hc (fun m => h z m t) hu hx hy hhi).trans
      (absorb hη he hc hA hpos (hT.trans (pow_le_pow_right₀
        (Real.one_le_rpow (by norm_num) hη.le) ht)) hv)
  have hzero : u = 0 := Nat.eq_zero_of_not_pos hpos
  rw [hzero] at hu
  exact (Nat.cast_le.mpr (empty_rank hu hx)).trans
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hA (by positivity))

end Requests
end InvariantTensorRank
