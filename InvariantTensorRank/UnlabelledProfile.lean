module

public import InvariantTensorRank.UnlabelledUpper
public import InvariantTensorRank.Leading

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K]
variable {ι Q H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q]
variable [Fintype H] [DecidableEq H]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u B : ℕ} (d : Q)

theorem unlabelled_asymptotic (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
    (h : shared z (M := Tickets m) Sigma.fst) (d : Q) (e : Fin n ↪ H × Q) :
    asymptoticRank (unlabelled p z K m) ≤
      2 ^ (Fintype.card (∀ i, I i) * Fintype.card H + ∑ j, m j) *
        asymptoticRank (sharing d z K m) := by
  rw [unlabelled_encode e p z m K h d]
  let D := fun a => localMap (sharing d z K m) (digitMap e p z m K a)
  have hR := sharing_pos (z := z) (m := m) d K h
  refine (sum_bound _ D hR (fun _ _ => localMap_asymptotic _ _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (asymptotic_nonneg _)
  rw [Finset.card_univ]
  exact_mod_cast summary_card (H := H) m

variable [∀ i, Nonempty (I i)]
theorem unlabelled_rank_envelope (hz : regular p z) (hs : supportBound p z s c u)
    (hne : s.Nonempty) (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hub : n ≤ (2*B*u) * Fintype.card Q) :
    ∃ m ∈ s, (∀ a ∈ s, rank (sharing d z K a) ≤ rank (sharing d z K m)) ∧
      rank (sharing d z K m) ≤ rank X ∧ (rank X : ℝ) ≤
      2 ^ (cost (Fintype.card (∀ i, I i)) B * u) * rank (sharing d z K m) := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (fun a => rank (sharing d z K a)) hne
  refine ⟨m,hm,hmax,(unlabelled_lower d hz hs hx hn hm).1,?_⟩
  let G := Fintype.card (∀ i, I i)
  let F := fun a => c a • unlabelled p z K a
  let D := G * (2*B*u) + u
  let R := rank (sharing d z K m)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin (2*B*u) × Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hub)
  have hr (a) (ha : a ∈ s) : (rank (F a) : ℝ) ≤ 2^D * R := by
    have h₁ := unlabelled_rank (K := K) e p z a (hs a ha).1.2.1 d
    rw [Fintype.card_fin] at h₁
    refine (Nat.cast_le.mpr (rank_smul _ _)).trans (h₁.trans ?_)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (hs a ha).1.1 _))
      (Nat.cast_le.mpr (hmax a ha)) (by positivity) (by positivity)
  refine (show (rank X : ℝ) ≤ s.card * (2^D * R) from
    hx.symm ▸ rank_sum_le _ F _ hr).trans ?_
  refine (mul_le_mul_of_nonneg_right (support_card hs) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show G*u + D = cost G B*u by unfold cost D; ring]

theorem unlabelled_asymptotic_envelope (hz : regular p z) (hs : supportBound p z s c u)
    (hm : m ∈ s) (hmax : ∀ a ∈ s,
      asymptoticRank (sharing d z K a) ≤ asymptoticRank (sharing d z K m))
    (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hub : n ≤ (2*B*u) * Fintype.card Q) :
    asymptoticRank (sharing d z K m) ≤ asymptoticRank X ∧ asymptoticRank X ≤
      2 ^ (cost (Fintype.card (∀ i, I i)) B * u) * asymptoticRank (sharing d z K m) := by
  refine ⟨(unlabelled_lower d hz hs hx hn hm).2,?_⟩
  let G := Fintype.card (∀ i, I i)
  let F := fun a => c a • unlabelled p z K a
  let D := G * (2*B*u) + u
  let R := asymptoticRank (sharing d z K m)
  have hR : 1 ≤ R := sharing_pos d K (hs _ hm).1.2.1
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin (2*B*u) × Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hub)
  have hr (a) (ha : a ∈ s) : asymptoticRank (F a) ≤ 2^D * R := by
    have h₁ := unlabelled_asymptotic (K := K) p z a (hs a ha).1.2.1 d e
    rw [Fintype.card_fin] at h₁
    refine (asymptotic_smul _ _).trans (h₁.trans ?_)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (hs a ha).1.1 _))
      (hmax a ha) (asymptotic_nonneg _) (by positivity)
  have hb : 1 ≤ (2:ℝ)^D * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
  refine (show asymptoticRank X ≤ s.card * (2^D * R) from
    hx.symm ▸ sum_bound _ F hb hr).trans ?_
  refine (mul_le_mul_of_nonneg_right (support_card hs) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show G*u + D = cost G B*u by unfold cost D; ring]


universe v
/-- A single base field controls all extension fields, lengths, and nonempty short supports.
The leading base is maximized at width two, even when the actual width is one. -/
theorem unlabelled_profile (F : Type*) [Field F]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [Algebra F K] (n : ℕ)
      (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
      (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K)
      (X : (∀ i, Content (p i)) → K) (u B t : ℕ),
      regular p z → supportBound p z s c u → s.Nonempty →
      X = (∑ a ∈ s, c a • unlabelled p z K a) →
      (∀ i, u * (2^t * 2^Fintype.card ι) * Fintype.card (I i) ≤ n) →
      n ≤ (2*B*u) * 2^t →
      let A := fun a => asymptoticRank (unitGraph K (fun v i => v i ≠ z i) a)
      let L := (2:ℝ) ^ (cost (Fintype.card (∀ i, I i)) B * u)
      ∃ m ∈ s, (∀ a ∈ s, A a ≤ A m) ∧ A m ^ t ≤ asymptoticRank X ∧
        asymptoticRank X ≤ L * A m ^ t ∧
        (rank X : ℝ) ≤ L * (C * (2 ^ η) ^ (u*t) * A m ^ t) := by
  obtain ⟨C,hC,hg⟩ := fixed_graph_control.{v} F ι (∀ i, I i) hη
  refine ⟨C,hC,fun K _ _ n p z s c X u B t hz hs hne hx hn hub => ?_⟩
  let w := fun (v : ∀ i, I i) i => v i ≠ z i
  let A := fun a => asymptoticRank (unitGraph K w a)
  let d : Bits t := fun _ => false
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s A hne
  have hc : Fintype.card (Bits t) = 2^t := by simp [Bits]
  rw [← hc] at hn hub
  have he (a) (ha : a ∈ s) : asymptoticRank (sharing d z K a) = A a ^ t := by
    apply graph_exponent w a t
    intro j
    obtain ⟨i,hi,_⟩ := (hs a ha).1.2.1 j (Classical.arbitrary ι)
    exact ⟨i,hi⟩
  have hmax' (a) (ha : a ∈ s) :
      asymptoticRank (sharing d z K a) ≤ asymptoticRank (sharing d z K m) := by
    rw [he a ha,he m hm]
    exact pow_le_pow_left₀ (asymptotic_nonneg _) (hmax a ha) t
  obtain ⟨hl,hu⟩ := unlabelled_asymptotic_envelope d hz hs hm hmax' hx hn hub
  rw [he m hm] at hl hu
  refine ⟨m,hm,hmax,hl,hu,?_⟩
  obtain ⟨b,hb,_,_,hr⟩ := unlabelled_rank_envelope d hz hs hne hx hn hub
  refine hr.trans (mul_le_mul_of_nonneg_left ((hg K w b t).trans ?_) (by positivity))
  have htw : 1 ≤ (2:ℝ)^η := Real.one_le_rpow (by norm_num) hη.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ htw (Nat.mul_le_mul_right t (hs b hb).1.1)) (by positivity))
    ((hmax' b hb).trans_eq (he m hm)) (asymptotic_nonneg _) (by positivity)

end Requests
end InvariantTensorRank
