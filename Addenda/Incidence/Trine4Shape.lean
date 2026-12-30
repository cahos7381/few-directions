module

public import Addenda.Incidence.Trine4Degree

/-!
# The four monomials in degree two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

structure Quad (X : Finset ℂ) (x y z w : ℂ) : Prop where
  hx : x ∈ X
  hy : y ∈ X
  hz : z ∈ X
  hw : w ∈ X
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w
  list : X = {x,y,z,w}

theorem quad (hc : X.card=4) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hw : w ∈ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) : Quad X x y z w :=
  ⟨hx,hy,hz,hw,hxy,hxz,hxw,hyz,hyw,hzw,(eq_of_subset_of_card_le
    (insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw))))
    (by simp [hc,hxy,hxz,hxw,hyz,hyw,hzw])).symm⟩

structure Shape (h : ℕ) (X Y : Finset ℂ) (E : ℂ → ℂ → ℤ) (α β γ x y z w : ℂ) : Prop
    where
  q : Quad X x y z w
  o : Ordered h Y α β γ
  ex : E x β=2
  ey : E y γ=2
  ez : E z β=1
  ew : E w γ=1

namespace Layout
variable (g : Layout X Y E J C ρ)
include g

theorem partner_apart (hd : J=2) (O : Ordered h Y α β γ)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (ex : E x β=J) (ey : E y γ=J) (ez : E z β=1) (ez' : E z γ=1) : False := by
  have ha := g.others_zero hx O.second ex O.first O.xy
  have hb := g.others_zero hy O.third ey O.first O.xz
  have hc : E z α=0 := by
    have he := g.rows _ hz
    rw [O.list] at he
    simp [O.xy,O.xz,O.yz,ez,ez',hd] at he
    omega
  obtain ⟨w,hw,hw'⟩ := not_subset.mp (show ¬ X ⊆ ({x,y,z}:Finset ℂ) by
    intro hs
    have hv := (card_le_card hs).trans card_le_three
    rw [g.four] at hv;omega)
  simp only [mem_insert,mem_singleton,not_or] at hw'
  have hxz : x ≠ z := by rintro rfl;omega
  have hyz : y ≠ z := by rintro rfl;omega
  have h₁ := g.third_zero hx hz hxz O.second (by omega) (by omega) hw hw'.1 hw'.2.2
  have h₂ := g.third_zero hy hz hyz O.third (by omega) (by omega) hw hw'.2.1 hw'.2.2
  have h₃ : E w α=2 := by
    have he := g.rows _ hw
    rw [O.list] at he
    simpa [O.xy,O.xz,O.yz,h₁,h₂,hd] using he
  obtain ⟨v,hv,hn,he⟩ := g.partner hw O.first (by omega)
  have hy' := g.others_zero hy O.third ey O.second O.yz
  have hu : X = {x,y,z,w} := (quad g.four hx hy hz hw (by rintro rfl;omega)
    hxz (Ne.symm hw'.1) hyz (Ne.symm hw'.2.1) (Ne.symm hw'.2.2)).list
  rw [hu] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> first | omega | exact hn rfl

end Layout


namespace Layout
variable (g : Layout X Y E J C ρ)
include g

theorem quadratic (Q : TripleSet h Y) (hd : J=2) :
    ∃ α β γ x y z w, Shape h X Y E α β γ x y z w := by
  obtain ⟨x,hx,y,hy,hne,⟨β,hb,ex⟩,⟨γ,hc,ey⟩⟩ := g.two_rows
  have hn : β ≠ γ := by rintro rfl;exact g.simple (by omega) hx hy hne hb ex ey
  obtain ⟨α,O⟩ := Q.ordered (mem_offDiag.mpr ⟨hb,hc,hn⟩)
  obtain ⟨z,hz,hzx,hz'⟩ := g.partner hx hb (by omega)
  obtain ⟨w,hw,hwy,hw'⟩ := g.partner hy hc (by omega)
  have ez := (g.peak_size (by omega) hx hb ex hz hzx hz').2
  have ew := (g.peak_size (by omega) hy hc ey hw hwy hw').2
  have hzw : z ≠ w := by
    rintro rfl
    exact g.partner_apart hd O hx hy hz ex ey ez ew
  have hyz : y ≠ z := by
    rintro rfl
    exact hz'.ne' (g.others_zero hy hc ey hb hn)
  have hxw : x ≠ w := by
    rintro rfl
    exact hw'.ne' (g.others_zero hx hb ex hc hn.symm)
  exact ⟨α,β,γ,x,y,z,w,quad g.four hx hy hz hw hne hzx.symm hxw hyz hwy.symm hzw,
    O,ex.trans hd,ey.trans hd,ez,ew⟩

end Layout

end Four

end Trine

end Trace

end Directions
