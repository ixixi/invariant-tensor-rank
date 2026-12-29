module

public import InvariantTensorRank.Rows
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word
open Equiv

variable {A K : Type*} [Field K] {n : ℕ} {p : Sym A n}

/-- Functions on words obtained by linear combinations of tests on at most t positions. -/
def pinned (K : Type*) [Field K] (p : Sym A n) (t : ℕ) : Submodule K (Content p → K) :=
  Submodule.span K {w | ∃ s : Finset (Fin n), s.card ≤ t ∧
    ∀ x y : Content p, (∀ a ∈ s, x.val a = y.val a) → w x = w y}

theorem act_mul (σ τ : Perm (Fin n)) (x : Content p) :
    act p (σ * τ) x = act p τ (act p σ x) := rfl

theorem perm_fixing (s : Finset (Fin n)) (x y : Content p)
    (h : ∀ a ∈ s, x.val a = y.val a) :
    ∃ σ : Perm (Fin n), (∀ a ∈ s, σ a = a) ∧ act p σ y = x := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨σ,hσ⟩ := perm_of_profile (x.property.trans y.property.symm)
    exact ⟨σ,by simp,Subtype.ext hσ⟩
  | @insert a s ha ih =>
    obtain ⟨σ,hσ,e⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨swap a (σ a) * σ,?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · simp
      have hne : b ≠ a := by rintro rfl; contradiction
      rw [Perm.mul_apply,hσ b hb,swap_apply_of_ne_of_ne hne]
      exact fun he => hne (σ.injective ((hσ b hb).trans he))
    have hy : y.val (σ a) = y.val a := (congrArg (fun z : Content p => z.val a) e).trans
      (h a (Finset.mem_insert_self _ _))
    have he : act p (swap a (σ a)) y = y := by
      apply Subtype.ext
      funext b
      change y.val (swap a (σ a) b) = _
      simp only [swap_apply_def]
      split_ifs with hb hb
      · rw [hb,hy]
      · rw [hb,hy]
      · rfl
    rw [act_mul,he,e]

theorem pinned_translate {t : ℕ} {w : Content p → K} (h : w ∈ pinned K p t)
    (σ : Perm (Fin n)) : w ∘ act p σ ∈ pinned K p t := by
  unfold pinned at *
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,h⟩ := hu
    exact Submodule.subset_span ⟨s.image σ, Finset.card_image_le.trans hs,
      fun _ _ he => h _ _ (fun a ha => he _ (Finset.mem_image_of_mem σ ha))⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha

theorem pinned_perm_diff {t : ℕ} {w : Content p → K} {s : Finset (Fin n)}
    (h : ∀ a ∉ s, ∀ b ∉ s, w - w ∘ act p (swap a b) ∈ pinned K p t)
    (σ : Perm (Fin n)) (hs : ∀ a ∈ s, σ a = a) :
    w - w ∘ act p σ ∈ pinned K p t := by
  by_cases he : ∀ a, σ a = a
  · have hσ : act p σ = (1 : Perm (Content p)) := by
      ext x b
      exact congrArg x.val (he b)
    rw [hσ]
    change w - w ∈ _
    simp
  obtain ⟨a,ha⟩ := not_forall.mp he
  have hna : a ∉ s := fun hh => ha (hs a hh)
  have hnb : σ a ∉ s := fun hh => ha (σ.injective (hs _ hh))
  have hτ (b : Fin n) (hb : b ∈ s) : (swap a (σ a) * σ) b = b := by
    rw [Perm.mul_apply, hs b hb]
    exact swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro he; exact hnb (he ▸ hb))
  have h1 := pinned_perm_diff h (swap a (σ a) * σ) hτ
  have h2 := pinned_translate h1 (swap a (σ a))
  have he' : (w - w ∘ act p (swap a (σ a) * σ)) ∘ act p (swap a (σ a)) =
      w ∘ act p (swap a (σ a)) - w ∘ act p σ := by
    funext x
    simp only [Function.comp_apply,Pi.sub_apply,← act_mul]
    simp [← mul_assoc]
  rw [he'] at h2
  simpa only [sub_add_sub_cancel] using (pinned K p t).add_mem (h _ hna _ hnb) h2
termination_by σ.support.card
decreasing_by exact Perm.card_support_swap_mul ha

/-- In characteristic zero the coset of a function fixed by the
unmarked transpositions has a representative depending only on marked sites. -/
theorem pinned_of_diff [CharZero K] {t : ℕ} {w : Content p → K} {s : Finset (Fin n)}
    (hs : s.card ≤ t)
    (h : ∀ a ∉ s, ∀ b ∉ s, w - w ∘ act p (swap a b) ∈ pinned K p t) :
    w ∈ pinned K p t := by
  classical
  let S := Finset.univ.filter fun σ : Perm (Fin n) => ∀ a ∈ s, σ a = a
  have hm (σ : Perm (Fin n)) : σ ∈ S ↔ ∀ a ∈ s, σ a = a := by simp [S]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨1, (hm _).mpr (by simp)⟩
  let g := ∑ σ ∈ S, w ∘ act p σ
  have hg : g ∈ pinned K p t := by
    refine Submodule.subset_span ⟨s,hs,fun x y he => ?_⟩
    obtain ⟨τ,hτ,rfl⟩ := perm_fixing s x y he
    simp only [g,Finset.sum_apply,Function.comp_apply]
    refine Finset.sum_bij' (fun σ _ => τ * σ) (fun σ _ => τ⁻¹ * σ) ?_ ?_
      (fun _ _ => by simp) (fun _ _ => by simp) (fun σ _ => rfl)
    · intro σ hσ
      exact (hm _).mpr fun a ha => by rw [Perm.mul_apply,(hm _).mp hσ a ha,hτ _ ha]
    · intro σ hσ
      exact (hm _).mpr fun a ha => by
        rw [Perm.mul_apply,(hm _).mp hσ a ha]
        exact τ.injective ((τ.apply_symm_apply _).trans (hτ _ ha).symm)
  have hd : (∑ σ ∈ S, (w - w ∘ act p σ)) ∈ pinned K p t :=
    Submodule.sum_mem _ (fun σ hσ => pinned_perm_diff h σ ((hm σ).mp hσ))
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul K] at hd
  have hc := (pinned K p t).add_mem hd hg
  rw [show (∑ σ ∈ S, w ∘ act p σ) = g from rfl,sub_add_cancel] at hc
  exact ((pinned K p t).smul_mem_iff (show (S.card : K) ≠ 0 by exact_mod_cast hpos.ne')).mp hc

def stable (W : Submodule K (Content p → K)) : Prop :=
  ∀ w ∈ W, ∀ σ : Perm (Fin n), w ∘ act p σ ∈ W

theorem differences [CharZero K] {W : Submodule K (Content p → K)} (hs : stable W)
    {t : ℕ} (h : ¬ W ≤ pinned K p t) (l : ℕ) (hl : l ≤ t/2 + 1) :
    ∃ (w : Content p → K) (a b : Fin l → Fin n), w ∈ W ∧ w ∉ pinned K p t ∧
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      ∀ (x : Content p) (j : Fin l), x.val (a j) = x.val (b j) → w x = 0 := by
  induction l with
  | zero =>
    obtain ⟨w,hw,hn⟩ := Set.not_subset.mp (show ¬ (W : Set (Content p → K)) ⊆ (pinned K p t : Set (Content p → K)) from h)
    exact ⟨w,Fin.elim0,Fin.elim0,hw,hn,(fun {i} => Fin.elim0 i),
      (fun {i} => Fin.elim0 i),fun i => Fin.elim0 i,fun _ j => Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨w,a,b,hw,hn,ha,hb,hab,hzero⟩ := ih (by omega)
    let s := Finset.univ.image a ∪ Finset.univ.image b
    have hcard : s.card ≤ t :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
        Finset.card_image_le).trans (by simp; omega))
    have hex : ∃ c ∉ s, ∃ d ∉ s, w - w ∘ act p (swap c d) ∉ pinned K p t := by
      by_contra! h'
      exact hn (pinned_of_diff hcard h')
    obtain ⟨c,hc,d,hd,hnew⟩ := hex
    have hcd : c ≠ d := by
      rintro rfl
      apply hnew
      have he : w ∘ act p (swap c c) = w := by
        funext x
        exact congrArg w (Subtype.ext (by ext; simp [act]))
      rw [he,sub_self]; exact Submodule.zero_mem _
    have hca (i : Fin l) : a i ≠ c := fun he =>
      hc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    have hda (i : Fin l) : a i ≠ d := fun he =>
      hd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    have hcb (i : Fin l) : b i ≠ c := fun he =>
      hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    have hdb (i : Fin l) : b i ≠ d := fun he =>
      hd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    refine ⟨_,Fin.cons c a,Fin.cons d b,W.sub_mem hw (hs _ hw _),hnew,?_,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [ha.eq_iff,hca,fun k => (hca k).symm]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hb.eq_iff,hdb,fun k => (hdb k).symm]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hcd,hda,fun k => (hcb k).symm,hab]
    · intro x j he
      rw [Pi.sub_apply,Function.comp_apply]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at he
        have he' : act p (swap c d) x = x := by
          apply Subtype.ext
          funext i
          change x.val (swap c d i) = _
          simp only [swap_apply_def]
          split_ifs with hi hi
          · rw [hi,he]
          · rw [hi,he]
          · rfl
        rw [he',sub_self]
      | succ j =>
        simp only [Fin.cons_succ] at he
        have h' : (act p (swap c d) x).val (a j) = (act p (swap c d) x).val (b j) := by
          change x.val (swap c d (a j)) = x.val (swap c d (b j))
          rwa [swap_apply_of_ne_of_ne (hca j) (hda j),swap_apply_of_ne_of_ne (hcb j) (hdb j)]
        rw [hzero _ _ he,hzero _ _ h',sub_self]

end Word
end InvariantTensorRank
