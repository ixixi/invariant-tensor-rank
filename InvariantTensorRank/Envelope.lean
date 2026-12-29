module

public import InvariantTensorRank.Factors

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u B : ℕ} (d : Q)

def sharing (z : ∀ i, I i) (K : Type*) [Field K] (m : (∀ i, I i) → ℕ) :=
  broadcast d (active z (M := Tickets m) Sigma.fst) K

theorem maximal_sharing [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hm : Maximal (fun a => a ∈ s) m) :
    ∃ L : ∀ i, (Tickets m → Q) → Content (p i) → K,
      localMap X L = (c m * ((∏ v, (m v).factorial : ℕ) : K)) • sharing d z K m := by
  obtain ⟨x,f,hf⟩ := (hs m hm.1).1.2.2
  have hcard (i : ι) : Fintype.card (Tickets m × Place ι Q) ≤ n / Fintype.card (I i) := by
    rw [Nat.le_div_iff_mul_le Fintype.card_pos,Fintype.card_prod,ticket_count]
    simp only [Place,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hs m hm.1).1.1)).trans (hn i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((hcard (Classical.arbitrary ι)).trans ((Nat.div_le_self _ _).trans_eq (Fintype.card_fin n).symm))
  obtain ⟨L⟩ := allocate p z _ e hf (fun i => (hcard i).trans (hz i _)) (d,fun _ : ι => false)
  have hg := (hs m hm.1).1.2.1
  choose l hl using fun j => hg j (Classical.arbitrary ι)
  refine ⟨probe L l d K,?_⟩
  change extract L l d K X = _
  rw [hx,map_sum,Finset.sum_eq_single_of_mem m hm.1]
  · rw [map_smul,extract_factor L l d K hg (fun j => (hl j).1),mul_smul]
    rfl
  intro a ha hne
  have h0 : extract L l d K (diagram p z K a) = 0 := by
    apply extract_zero L l d K hg (fun j => (hl j).1) _ (hs _ ha).1.2.1
    intro tag htag
    have hle := complete_le htag
    exact hne (le_antisymm (hm.2 ha hle) hle)
  rw [map_smul,h0,smul_zero]

theorem sharing_lower [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hm : m ∈ s) :
    rank (sharing d z K m) ≤ rank X ∧ asymptoticRank (sharing d z K m) ≤ asymptoticRank X := by
  obtain ⟨b,hb,hmax⟩ := s.exists_le_maximal hm
  obtain ⟨L,hL⟩ := maximal_sharing d hz hs hx hn hmax
  let e : Tickets m ↪ Tickets b := ⟨fun j => ⟨j.1,Fin.castLE (hb j.1) j.2⟩,by
    rintro ⟨a,i⟩ ⟨c,j⟩ he
    have he' : a = c := congrArg Sigma.fst he
    subst c
    have hh : i.val = j.val := congrArg (fun k : Tickets b => k.2.val) he
    rw [Fin.ext hh]⟩
  have hg := (hs b hmax.1).1.2.1
  have hl := broadcast_mono K d (active z (M := Tickets b) Sigma.fst)
    (fun j => by obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι); exact ⟨i,hi⟩) e
  let a := c b * ((∏ v, (b v).factorial : ℕ) : K)
  have ha : a ≠ 0 := mul_ne_zero (hs b hmax.1).2
    (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _))
  have he : sharing d z K b = a⁻¹ • localMap X L := by rw [hL,inv_smul_smul₀ ha]
  refine ⟨hl.1.trans ?_,hl.2.trans ?_⟩
  · change rank (sharing d z K b) ≤ _
    rw [he]
    exact (rank_smul _ _).trans (localMap_rank _ _)
  · change asymptoticRank (sharing d z K b) ≤ _
    rw [he]
    exact (asymptotic_smul _ _).trans (localMap_asymptotic _ _)

theorem rank_envelope [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hne : s.Nonempty) (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hub : n ≤ (2*B*u) * Fintype.card Q) :
    ∃ m ∈ s, (∀ a ∈ s, rank (sharing d z K a) ≤ rank (sharing d z K m)) ∧
      rank (sharing d z K m) ≤ rank X ∧ (rank X : ℝ) ≤
      2 ^ (cost (Fintype.card (∀ i, I i)) B * u) * rank (sharing d z K m) := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (fun a => rank (sharing d z K a)) hne
  refine ⟨m,hm,hmax,(sharing_lower d hz hs hx hn hm).1,?_⟩
  let G := Fintype.card (∀ i, I i)
  let F := fun a => c a • diagram p z K a
  let D := G * (2*B*u) + u
  let R := rank (sharing d z K m)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin (2*B*u) × Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hub)
  have hr (a) (ha : a ∈ s) : (rank (F a) : ℝ) ≤ 2^D * R := by
    have h₁ := diagram_upper (K := K) p z a (hs a ha).1.2.1 d e
    rw [Fintype.card_fin] at h₁
    refine (Nat.cast_le.mpr (rank_smul _ _)).trans (h₁.trans ?_)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (hs a ha).1.1 _))
      (Nat.cast_le.mpr (hmax a ha)) (by positivity) (by positivity)
  refine (show (rank X : ℝ) ≤ s.card * (2^D * R) from
    hx.symm ▸ rank_sum_le _ F _ hr).trans ?_
  refine (mul_le_mul_of_nonneg_right (support_card hs) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show G*u + D = cost G B*u by unfold cost D; ring]

end Requests
end InvariantTensorRank
