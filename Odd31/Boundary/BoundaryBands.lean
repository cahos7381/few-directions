/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryBinary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! Apply a finite set of interpolation weights to adjacent elements of a
real set. Adjacent intervals have disjoint interiors, so the gains multiply. -/

variable {A B T : Finset ℝ} {L a b x y q : ℝ} {r s : ℕ}

def mix (L a b x : ℝ) := L*a + (b-a)*x

def bands (B T : Finset ℝ) (L : ℝ) : Finset ℝ :=
  B.biUnion fun a => B.biUnion fun b => T.image (mix L a b)

theorem mem_bands : y ∈ bands B T L ↔
    ∃ a∈B, ∃ b∈B, ∃ x∈T, mix L a b x = y := by
  simp only [bands,mem_biUnion,mem_image]

theorem bands_bound (hT : ∀ x∈T, 0≤x ∧ x≤L) {u : ℝ} (hu : ∀ a∈B,a≤u)
    (hy : y∈bands B T L) : y ≤ L*u := by
  obtain ⟨a,ha,b,hb,x,hx,rfl⟩ := mem_bands.mp hy
  have h₁ := mul_le_mul_of_nonneg_left (hu a ha) (sub_nonneg.mpr (hT x hx).2)
  have h₂ := mul_le_mul_of_nonneg_left (hu b hb) (hT x hx).1
  unfold mix
  linarith

theorem bands_count (hz : 0∈T) (hT : ∀ x∈T, 0≤x ∧ x≤L) (B : Finset ℝ) :
    (B.card-1)*(T.card-1) ≤ (bands B T L).card-1 := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | @insert a B ha ih =>
    have hn : a∉B := fun hm => (ha a hm).false
    rw [card_insert_of_notMem hn]
    by_cases he : B.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨u,hu,hm⟩ := B.exists_max_image id he
    have hl := ha u hu
    let H := (T.erase 0).image (mix L u a)
    have hh : H.card = T.card-1 := by
      have hi : Function.Injective (mix L u a) := by
        intro x y h
        exact mul_left_cancel₀ (sub_ne_zero.mpr hl.ne') (add_left_cancel h)
      exact (card_image_of_injective _ hi).trans (card_erase_of_mem hz)
    have hd : Disjoint (bands B T L) H := by
      apply disjoint_left.mpr
      intro z hb hh'
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hh'
      obtain ⟨ht',ht⟩ := mem_erase.mp ht
      have ht₀ := lt_of_le_of_ne (hT _ ht).1 (Ne.symm ht')
      have h₀ := bands_bound hT (u:=u) hm hb
      exact (not_le.mpr (lt_add_of_pos_right (L*u) (mul_pos (sub_pos.mpr hl) ht₀))) h₀
    have hs : bands B T L ∪ H ⊆ bands (insert a B) T L := by
      intro z hz'
      apply mem_bands.mpr
      rcases mem_union.mp hz' with hz'|hz'
      · obtain ⟨w,hw,b,hb,h⟩ := mem_bands.mp hz'
        exact ⟨w,mem_insert_of_mem hw,b,mem_insert_of_mem hb,h⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz'
      exact ⟨u,mem_insert_of_mem hu,a,mem_insert_self ..,t,(mem_erase.mp ht).2,rfl⟩
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd,hh] at hc
    have hp := card_pos.mpr he
    have hb : 0 < (bands B T L).card :=
      card_pos.mpr ⟨_,mem_bands.mpr ⟨u,hu,u,hu,0,hz,rfl⟩⟩
    rw [Nat.add_sub_cancel,show B.card = B.card-1+1 from by omega,Nat.add_mul,one_mul]
    omega

def Conjugates (A : Finset ℝ) (r : ℕ) (q : ℝ) : Prop :=
  ∀ s t, Near A s (fun x => x+t) → Near A (s+2*r) (fun x => x+q*t)

theorem conjugates (hq : q≠0) (hg : Near A r (fun x => q*x+b)) : Conjugates A r q := by
  intro s t ht
  apply Near.mono _ (show r+s+r ≤ s+2*r by omega)
  apply shift (hg.comp ht) hg (onto hq b)
  intro x
  simp only [Function.comp_apply]
  ring

theorem Conjugates.neg (h : Conjugates A r q) : Conjugates A r (-q) := by
  intro s t ht
  rw [neg_mul]
  exact (h s t ht).inv (by intro x; simp) (by intro x; simp)

theorem large_scale (hq : q≠0) (hp : q≠1) (hm : q≠-1)
    (hg : Near A r (fun x => q*x+b)) : ∃ p : ℝ, 1<p ∧ Conjugates A r p := by
  have hi : Near A r (fun x => q⁻¹*x + (-b/q)) := by
    apply hg.inv <;> intro x <;> dsimp only <;> field_simp <;> ring
  have h (t : ℝ) (hc : Conjugates A r t) : Conjugates A r |t| := by
    rcases le_total 0 t with ht|ht
    · rwa [abs_of_nonneg ht]
    rw [abs_of_nonpos ht]
    exact hc.neg
  by_cases h₁ : 1 < |q|
  · exact ⟨_,h₁,h q (conjugates hq hg)⟩
  have h₂ : |q| < 1 := lt_of_le_of_ne (le_of_not_gt h₁)
    (fun he => ((abs_eq (by norm_num : (0:ℝ)≤1)).mp he).elim hp hm)
  exact ⟨|q⁻¹|,by rw [abs_inv]; exact one_lt_inv₀ (abs_pos.mpr hq) |>.mpr h₂,
    h q⁻¹ (conjugates (inv_ne_zero hq) hi)⟩

end Words

end Boundary

end Directions.Critical
