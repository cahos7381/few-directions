module

public import Directions.Reduction.BandGapCluster

/-!
# Finite strip capacity paid from a tight cluster of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {A Y T : Finset ℂ} {δ R B : ℝ} {d : ℂ} {H L : ℕ} {radius : ℕ → ℝ}

def budget (P : Finset ℂ) (s : ℝ) (a : ℕ) (d : ℂ) : ℝ :=
  ((node (codes P) s d).card + 1 : ℝ) / (1 - (a:ℝ)⁻¹)

/-- Uniform strip capacity for a given direction, expressed without marked points. -/
def capacity (P : Finset ℂ) (s g : ℝ) (a : ℕ) (d : ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → code u = d → ∀ S ⊆ P,
    (∀ p ∈ S, ∀ q ∈ S, |det u p - det u q| ≤ s*g/2) →
    (∃ p ∈ S, ∃ q ∈ S, (a:ℝ)*g < ‖q-p‖) →
    (S.card : ℝ) ≤ budget P s a d

theorem inverse_bounds (ha : 2 ≤ a) :
    (0:ℝ) < (a:ℝ)⁻¹ ∧ (a:ℝ)⁻¹ ≤ 1 / 2 := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast ha
  have h' : (0:ℝ) < a := by linarith
  exact ⟨by positivity,by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h⟩

theorem capacity_of_strip (hg : General P) (ha : 2 ≤ a) (hs : 0 ≤ s) (hgap : 0 < g) (d : ℂ) :
    capacity P s g a d := by
  intro u hu he S hS hslim hspan
  obtain ⟨p,hp,q,hq,hlen⟩ := hspan
  have hb := strip hg hS hp hq hu (show 0 < a by omega)
    hgap hs (w:=s*g/2) (by linarith) hlen hslim
  have hi := (inverse_bounds ha).2
  unfold budget
  rw [le_div_iff₀ (by linarith : 0 < 1-(a:ℝ)⁻¹), mul_comm, ← he]
  exact hb

/-- A metric version of the small-cluster direction budget. No regularity
hypothesis on the empirical direction distribution is used. -/
theorem local_budget (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ y ∈ Y, ‖y-x‖ ≤ B) (hR : δ < R)
    (ha : 2 ≤ a) (hgap : 0 < g) (hspan : (a:ℝ) * g < R)
    (hH : 0 < H) (hr : ∀ j, 0 ≤ radius j) (hmono : Antitone radius)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hres : 2*δ ≤ radius H * (R-δ))
    (hδ : ∀ j < H, 4 * δ ≤ radius j * g)
    (hB : ∀ j < H, 4 * (radius (j+1) * B) ≤ radius j * g) :
    ∃ j < H, ∃ T ⊆ codes P, Apart T (radius (j+1)) ∧
      cost (codes P) T (radius (j+1)) (radius j) (a:ℝ)⁻¹ + Y.card ≤
          (2 + 12 * (a:ℝ)⁻¹) * (lines P).card + (Y.card : ℝ) * L / H ∧
      ∀ d ∈ T, d ∈ Y.image (fan x) ∧
        A.card ≤ (part (codes P) T (radius (j+1)) d).card ∧
        capacity P (radius j) g a d := by
  have hn := disjoint_left.mp (separated hnear hfar hR) hx
  have hw := witness_labels (hA hx) hY hn
  have hc := card_image_of_injOn (hg.fan_injective (hA hx) hY hn)
  have hd : ∀ d ∈ Y.image (fan x), (A.card : ℝ) ≤
      (node (codes P) (radius H) d).card :=
    fun _ hd => Nat.cast_le.mpr (dense hg hA hY hx hnear hfar hR (hr H) hres hd)
  rw [card_lines] at hsize
  have hkp : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  obtain ⟨hi,hii⟩ := inverse_bounds ha
  obtain ⟨j,hj,T,ht,hs,hg',hb⟩ := select_charge hw hH hi hii hkp hr hmono hsize hd
  have hc' := hb (fun d hdt => cluster_band hg hA hY hx hk hnear hfar hdiam hR
    (show 0 < a by omega) hgap hspan (hr (j+1)) (hr j) (hδ j hj) (hB j hj)
      (ht hdt) (hg' d hdt).1)
  rw [hc] at hc'
  rw [card_lines]
  refine ⟨j,hj,T,Subset.trans ht hw,hs,hc',?_⟩
  intro d hdt
  exact ⟨ht hdt,Nat.cast_le.mp (hg' d hdt).2.1,capacity_of_strip hg ha (hr j) hgap d⟩

end BandGap

end Directions
