module

public import Addenda.Configurations.EraseDegree

/-!
# Which normalized orders of deleted vertices can occur
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def Eligible (h e : ℕ) := 0 < e ∧ e ∣ h ∧ Odd (h/e)

theorem Eligible.even (a : Eligible h e) (hh : Even h) : Even e := by
  have hq := Nat.div_mul_cancel a.2.1
  have := Nat.odd_iff.mp a.2.2
  rw [Nat.even_iff,←hq,Nat.mul_mod,this,one_mul,Nat.mod_mod] at hh
  exact Nat.even_iff.mpr hh

theorem realize (hh : 0 < h) (hv : Even h) (hp : p ∈ roots h) (hn : ∀ z ∈ roots h, z^2 ≠ p)
    (he : Eligible h e) : ∃ t ∈ roots h, scale p t = e := by
  have hal := align he.1 (he.even hv) he.2.2 (p := p)
  rw [Nat.div_mul_cancel he.2.1] at hal
  obtain ⟨t,ht,hs⟩ := hal hp hn
  have hz := unit_ne (roots_unit hh ht)
  have hi : t^2/p = (Apex.edge e)⁻¹ := by
    rw [hs,div_eq_mul_inv,mul_inv,←mul_assoc,mul_inv_cancel₀
      (pow_ne_zero _ hz),one_mul]
  exact ⟨t,ht,by rw [scale,hi,←(Apex.edge_root he.1).inv.eq_orderOf]⟩

theorem possible (g : Grid O (roots h) u h) (hx : t ∈ roots h) :
    Eligible h (scale (code u) t) := by
  let e := scale (code u) t
  have hd : e ∣ h := by
    rw [show e = scale (code u) t from rfl,test_scale g.code_nz,bounded,←pow_mul,
      mul_comm 2,pow_mul,(mem_roots g.pos).mp hx,(mem_roots g.pos).mp g.old,one_pow]
  have hm : t ∈ Seven.zone (roots h) (code u) e :=
    mem_filter.mpr ⟨hx,(test_scale g.code_nz).mp (dvd_refl _)⟩
  refine ⟨Nat.pos_of_dvd_of_pos hd g.pos,hd,Nat.not_even_iff_odd.mp ?_⟩
  intro he
  have ht : 2 ∣ h/h.gcd e := by rw [Nat.gcd_eq_right hd];exact even_iff_two_dvd.mp he
  rw [Seven.empty g.pos ht g.old (fun _ hz => g.pair.axis_ne hz)] at hm
  exact notMem_empty _ hm

theorem fixed (g : Grid O (roots h) u h) (hx : t ∈ roots h) :
    scale (code u) t = 2 ↔ t = mate (code u) t := by
  have hp := g.code_nz
  have hz := g.nz hx
  have h₁ := g.pair.axis_ne hx
  have ht : scale (code u) t = 2 ↔ scale (code u) t ∣ 2 := by
    have := Nat.even_iff.mp ((possible g hx).even g.even)
    have := (possible g hx).1
    exact ⟨fun e => e ▸ dvd_refl _,fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e;omega⟩
  rw [ht,test_scale hp,bounded,sq_eq_sq_iff_eq_or_eq_neg,or_iff_right h₁,
    eq_comm (a := t),mate_eq hz,pow_two]

end Deletion
end Triple

end Trace

end Directions
