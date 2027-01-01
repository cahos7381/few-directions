/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferCompare

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Discarded rank edges and the comparison available on a patch
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ} {U V : Finset (ℂ × ℂ)}
  {c : ℕ → ℝ}


def Approved (P X Y : Finset ℂ) (V : Finset (ℂ × ℂ)) (H T S k : ℕ) (F : ℝ) :=
  ∀ p ∈ X, ∀ z ∈ Y, (p,z) ∉ V →
    H*T ≤ (lines P).card ∧
    ∀ ⦃h d : ℕ⦄, 0 < h → h ≤ H → d < (slopeSet P).card →
      Close (2*h*T) (tick P p z) d →
      ∀ i < (slopeSet P).card, (h:ℝ)*|Wiring.tilt P i-slope p z| ≤
        64*(F*k*4)*|Wiring.tilt P d-slope p z| → Close S (tick P p z) i

theorem Table.On.approve (hz : Z.On P C)
    (hc : ∀ x ∈ E, Comparable Z.M Z.N A (Z.label P) x)
    (hs : ∀ x ∈ E, SafePath Z.M b r s Z.f x)
    (hb : 0 < b) (hr : r ≤ s) (ht : 0 < T) (hv : 2^r*b=Z.N*T)
    (htop : frame A a H k*(Z.N*T) ≤ 2^s*b) (hfit : A*(H*T) ≤ Z.small)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k) :
    Approved P Z.X Z.Y ((range Z.M \ E).image Z.edge) H T (factor A a*k*T) k F := by
  intro p hp z hz' hbad
  obtain ⟨x,hx,he⟩ := Z.bij.surjOn (show (p,z) ∈ (↑(Z.X ×ˢ Z.Y) : Set (ℂ × ℂ)) from
    mem_product.mpr ⟨hp,hz'⟩)
  change x ∈ range Z.M at hx
  change Z.edge x = (p,z) at he
  have hE : x ∈ E := by
    by_contra hn
    exact hbad (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,he⟩)
  refine ⟨hz.enough_lines (hc x hE) (mem_range.mp hx) hfit hA,?_⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  intro h d hh hH hd hclose i hi hsmall
  rw [←hz.truth x] at hsmall
  exact hz.compare_width (hc x hE) (hs x hE) hb hr ht hv htop hF ha hA hk hh hH hd hclose hi
    hsmall

theorem discard_price
    (h₁ : q*(range M \ G).card ≤ M)
    (h₂ : ((G \ E).card:ℝ) ≤ 12*(v:ℝ) + Λ) (h₃ : q*(12*v) ≤ M) :
    q*((range M \ E).card:ℝ) ≤ 2*(M:ℝ)+q*Λ := by
  have hsub : range M \ E ⊆ (range M \ G) ∪ (G \ E) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    by_cases hv : x ∈ G
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hn⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hv⟩)
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  have hb' : ((range M \ E).card:ℝ) ≤ (range M \ G).card + ((G \ E).card:ℝ) := by
    exact_mod_cast hb
  have hh₁ : q*((range M \ G).card:ℝ) ≤ M := by exact_mod_cast h₁
  have hh₃ : q*(12*(v:ℝ)) ≤ M := by exact_mod_cast h₃
  have hq : (0:ℝ) ≤ q := by positivity
  linarith only [hh₁,hh₃,mul_le_mul_of_nonneg_left h₂ hq,mul_le_mul_of_nonneg_left hb' hq]

end Directions.BandGap.Lift.Polar
