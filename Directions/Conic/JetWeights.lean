module

public import Directions.Conic.JetNodes
public import Directions.Conic.JetRays

/-!
# A real-rooted polynomial at every label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def scale (P : Finset ℂ) (x : ℂ) := ∏ z∈P.erase x, (x.re-z.re)
def weight (P : Finset ℂ) (x : ℂ) := C (scale P x)⁻¹ * packet (holes P x)
def gaps (P : Finset ℂ) (x : ℂ) := ∏ z∈P.erase x, (track x-track z)

theorem scale_ne (hp : Regular P) (hx : x∈P) : scale P x≠0 :=
  prod_ne_zero_iff.mpr fun _ hz =>
    sub_ne_zero.mpr (hp.re_ne hx (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)

theorem weight_degree (hp : Regular P) (hx : x∈P) :
    (weight P x).natDegree=deficit P := by
  rw [weight,natDegree_C_mul (inv_ne_zero (scale_ne hp hx)),packet_degree,holes_card hp hx]

theorem weight_root (hp : Regular P) (hx : x∈P) (t : ℝ) :
    (weight P x).eval t=0 ↔ t∈holes P x := by
  rw [weight,eval_mul,eval_C,mul_eq_zero,or_iff_right (inv_ne_zero (scale_ne hp hx)),node]

theorem product (hp : Regular P) (hx : x∈P) :
    gaps P x=C (scale P x)*packet (seen P x) := by
  rw [gaps,scale,map_prod,packet,seen,prod_image (slope_injective hp hx),←prod_mul_distrib]
  apply prod_congr rfl
  intro z hz
  exact track_sub (hp.re_ne hx (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)

theorem fundamental (hp : Regular P) (hx : x∈P) :
    weight P x*gaps P x=packet (slopeSet P) := by
  rw [weight,product hp hx,mul_mul_mul_comm,←C_mul,inv_mul_cancel₀ (scale_ne hp hx),
    map_one,one_mul,holes,packet,packet,packet,prod_sdiff (seen_sub hx)]

end Jet

end Directions
