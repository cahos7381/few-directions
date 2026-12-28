module

public import Directions.Reduction.BandGapStrip

/-!
# A tight cluster produces dense labels and pays for each retained witness
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {A Y T : Finset ℂ} {δ R B : ℝ} {d : ℂ}

theorem witness_labels (hx : x ∈ P) (hY : Y ⊆ P) (hn : x ∉ Y) :
    Y.image (fan x) ⊆ codes P := by
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact code_sub_mem (hY hy) hx (fun h => hn (h ▸ hy))

theorem separated (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hR : δ < R) : Disjoint A Y := by
  apply disjoint_left.mpr
  intro z hz hy
  exact (not_le_of_gt hR) ((hfar z hy).trans (hnear z hz))

/-- Each far label sees every point of the cluster in the prescribed angular ball. -/
theorem dense (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hR : δ < R) (hr : 0 ≤ r) (hres : 2*δ ≤ r*(R-δ))
    (hd : d ∈ Y.image (fan x)) :
    A.card ≤ (node (codes P) r d).card := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
  have hn : y ∉ A := disjoint_left.mp (separated hnear hfar hR).symm hy
  have hsub : A.image (fan y) ⊆ node (codes P) r (fan x y) := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    have hzy : z ≠ y := fun h => hn (h ▸ hz)
    have hs : R - δ ≤ ‖z-y‖ := by
      have htriangle := dist_triangle y z x
      rw [dist_comm y z,dist_eq_norm,dist_eq_norm,dist_eq_norm] at htriangle
      linarith [hfar y hy,hnear z hz]
    refine mem_node.mpr ⟨code_sub_mem (hA hz) (hY hy) hzy,?_⟩
    rw [fan,code_sub_swap y x,fan]
    apply label_of_short_move (x:=x) (y:=y) (z:=z) (fun h => hn (h ▸ hx)) hzy
    linarith [hnear z hz,mul_le_mul_of_nonneg_left hs hr]
  have hc := card_le_card hsub
  rw [card_image_of_injOn (hg.fan_injective (hY hy) hA hn)] at hc
  exact hc

theorem unit_of_code (hd : d ∈ codes P) : ∃ u : ℂ, ‖u‖ = 1 ∧ code u = d := by
  obtain ⟨p,_,q,_,hne,rfl⟩ := mem_codes.mp hd
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨‖p-q‖⁻¹ • (p-q),?_,code_smul _ (by positivity)⟩
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖p-q‖⁻¹),
    inv_mul_cancel₀ hp.ne']

theorem assigned_near (hu : ‖u‖ = 1) (hr : 0 ≤ r) (hdiam : ‖y-x‖ ≤ B)
    (hxy : x ≠ y) (hp : fan x y ∈ part D T r (code u)) :
    |det u y - det u x| ≤ r * B := by
  exact (height_of_label hu hxy.symm (mem_part.mp hp).2.2).trans
    (mul_le_mul_of_nonneg_left hdiam hr)

theorem cluster_band (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ y ∈ Y, ‖y-x‖ ≤ B) (hR : δ < R)
    (ha : 0 < a) (hgap : 0 < g) (hspan : (a:ℝ) * g < R)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ : 4 * δ ≤ s * g) (hB : 4 * (r * B) ≤ s * g)
    (hd : d ∈ Y.image (fan x)) (ht : d ∈ part (codes P) T r d) :
    (1 - (a:ℝ)⁻¹) * ((Y.image (fan x) ∩ part (codes P) T r d).card + 2 : ℝ) ≤
      (node (codes P) s d).card + 1 := by
  have hdis := separated hnear hfar hR
  obtain ⟨u,hu,rfl⟩ := unit_of_code (witness_labels (hA hx) hY (disjoint_left.mp hdis hx) hd)
  let V := Y.filter fun y => fan x y ∈ part (codes P) T r (code u)
  have hv : V ⊆ Y := filter_subset _ _
  obtain ⟨y,hy,hyu⟩ := mem_image.mp hd
  have hyv : y ∈ V := mem_filter.mpr ⟨hy,hyu.symm ▸ ht⟩
  have hwidth (z) (hz : z ∈ A ∪ V) : |det u z - det u x| ≤ s*g/4 := by
    rcases mem_union.mp hz with h|h
    · rw [←det_diff]
      linarith [det_bound hu (z-x),hnear z h]
    · have hn : x ≠ z := fun e => disjoint_left.mp hdis hx (e.symm ▸ hv h)
      linarith [assigned_near hu hr (hdiam z (hv h)) hn (mem_filter.mp h).2]
  have hstrip := strip hg (union_subset hA (Subset.trans hv hY)) (mem_union_left V hx)
    (mem_union_right A hyv) hu ha hgap hs (w:=s*g/2) (by linarith)
    (hspan.trans_le (hfar y hy)) (fun p hp q hq => by
      have hh := abs_sub_le (det u p) (det u x) (det u q)
      rw [abs_sub_comm (det u x) (det u q)] at hh
      linarith [hwidth p hp,hwidth q hq])
  have hsub : Y.image (fan x) ∩ part (codes P) T r (code u) ⊆ V.image (fan x) := by
    intro b hb
    obtain ⟨hi,hp⟩ := mem_inter.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,hp⟩)
  have hcount := le_trans (card_le_card hsub) card_image_le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) hstrip
  · rw [card_union_of_disjoint (hdis.mono_right hv)]
    exact_mod_cast show (Y.image (fan x) ∩ part (codes P) T r (code u)).card + 2 ≤
      A.card + V.card by omega
  · have hap : (1:ℝ) ≤ a := by exact_mod_cast ha
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hap)

end BandGap

end Directions
