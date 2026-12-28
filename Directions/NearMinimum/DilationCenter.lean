module

public import Directions.NearMinimum.DilationEnergy

/-!
# Six points formed by three pairs with a common midpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

theorem affine_zero (g : Form) (ht : turn x y z ≠ 0)
    (hx : g.eval x = 0) (hy : g.eval y = 0) (hz : g.eval z = 0) (p : ℂ) : g.eval p = 0 := by
  have he : g.eval p * turn x y z =
      g.eval x * turn p y z + g.eval y * turn x p z + g.eval z * turn x y p := by
    simp only [Form.eval,turn,det,sub_re,sub_im]
    ring
  rw [hx,hy,hz] at he
  exact (mul_eq_zero.mp (by simpa using he : g.eval p * turn x y z = 0)).resolve_right ht

theorem even_quad (a b c d e f : ℝ) (w : ℂ) :
    ∃ g : Form, ∀ p, quadValue a b c d e f p - quadValue a b c d e f (w-p) = g.eval p := by
  refine ⟨⟨2*a*w.re+b*w.im+2*d,2*c*w.im+b*w.re+2*e,
    f-quadValue a b c d e f w⟩,?_⟩
  intro p
  simp only [quadValue,Form.eval,sub_re,sub_im]
  ring

theorem central_six (ht : turn x (w-x) y ≠ 0) (z : ℂ) :
    OnConic ({x,w-x,y,w-y,z,w-z} : Finset ℂ) := by
  have hc : ({x,w-x,y,w-y,z} : Finset ℂ).card ≤ 5 := by
    exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans
        (Nat.add_le_add_right card_le_two _)) _)) _)
  obtain ⟨a,b,c,d,e,f,hn,hq⟩ := Trace.five hc
  let Q := quadValue a b c d e f
  have hh : ∀ p ∈ ({x,w-x,y,w-y,z} : Finset ℂ), Q p=0 := hq
  have hx := hh x (by simp)
  have hx' := hh (w-x) (by simp)
  have hy := hh y (by simp)
  have hy' := hh (w-y) (by simp)
  have hz := hh z (by simp)
  obtain ⟨g,he⟩ := even_quad a b c d e f w
  change ∀ p, Q p - Q (w-p) = g.eval p at he
  have hz' : Q (w-z) = 0 := by
    have hg := affine_zero g ht (by rw [←he,hx,hx',sub_zero])
      (by rw [←he,sub_sub_cancel,hx',hx,sub_zero]) (by rw [←he,hy,hy',sub_zero]) z
    rw [←he,hz] at hg
    simpa using hg
  refine ⟨a,b,c,d,e,f,hn,?_⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hx
  · exact hx'
  · exact hy
  · exact hy'
  · exact hz
  exact hz'

end Dilations

end Directions
