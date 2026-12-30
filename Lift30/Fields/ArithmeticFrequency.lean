/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticFourier

/-!
# Selecting a nonzero frequency with positive real parts on all quotients
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

def defect (Q : Finset ℂ) (j : ℕ) : ℝ := ∑ g∈Q, (1-(g^j).re)

theorem budget (ht : 0<t) (ha : A⊆roots t) (hq : Q⊆roots t) (h1 : 1∈Q)
    (hb : 256*(A*Q).card≤257*A.card) :
    256*(∑ j∈range t, weight A j * defect Q j) ≤ (Q.card:ℝ) * ((t:ℝ) * A.card) := by
  simp_rw [defect,mul_sum]
  rw [sum_comm]
  have hi := sum_le_sum fun g hg => loss ht ha hq h1 hb (g:=g) hg
  simpa [mul_sum] using hi

theorem frequency (ht : 0<t) (ha : A⊆roots t) (hq : Q⊆roots t) (h1 : 1∈Q)
    (hb : 256*(A*Q).card≤257*A.card) (hn : A.Nonempty) (hl : 2*A.card<t)
    (hm : Q.card≤16*n) (hp : 0<n) :
    ∃ j, 0<j ∧ j<t ∧ 4*defect Q j<(n:ℝ) := by
  by_contra! hc
  have he (j : ℕ) (hj : j∈range t) : weight A j*(n:ℝ) ≤
      4*(weight A j*defect Q j) + if j=0 then (A.card:ℝ)^2*n else 0 := by
    by_cases h : j=0
    · subst j
      simp [weight_zero,defect]
    rw [ite_eq_right h,add_zero]
    have hi := hc j (Nat.pos_of_ne_zero h) (mem_range.mp hj)
    linarith [mul_le_mul_of_nonneg_left hi (show 0≤weight A j from Complex.normSq_nonneg _)]
  have hi := sum_le_sum he
  rw [←sum_mul,mass ht ha,sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_range.mpr ht)] at hi
  have hu : (Q.card:ℝ)≤16*n := by exact_mod_cast hm
  have hu' := (budget ht ha hq h1 hb).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hh : 2*(A.card:ℝ)<(t:ℝ) := by exact_mod_cast hl
  have hpos := card_pos.mpr hn
  have hh' := mul_lt_mul_of_pos_right hh (by positivity : 0<(A.card:ℝ)*n)
  linarith [show 0≤(t:ℝ)*A.card*n by positivity]

theorem unit_dist (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ‖x-y‖^2 = 2*(1-(x/y).re) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hx,hy,div_eq_mul_inv,inv_eq_of_mul_eq_one_right (unit_conj hy)]
  ring

theorem defect_triangle (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (j : ℕ) :
    1-((x/y)^j).re ≤ 2*(1-((x/z)^j).re) + 2*(1-((y/z)^j).re) := by
  have ax : ‖x^j‖=1 := by simp [hx]
  have ay : ‖y^j‖=1 := by simp [hy]
  have az : ‖z^j‖=1 := by simp [hz]
  simp_rw [div_pow]
  have hh := norm_sub_le (x^j-z^j) (y^j-z^j)
  rw [sub_sub_sub_cancel_right] at hh
  have hi := pow_le_pow_left₀ (norm_nonneg _) hh 2
  linarith [unit_dist ax ay,unit_dist ax az,unit_dist ay az,
    sq_nonneg (‖x^j-z^j‖-‖y^j-z^j‖)]

theorem defect_row (hu : UnitSet P) (hx : x∈P) (j : ℕ) :
    (∑ z∈P, (1-((x/z)^j).re)) ≤ defect (P/P) j := by
  have hi : Set.InjOn (fun z => x/z) (P:Set ℂ) := by
    intro y _ z _ e
    simp only [div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ (unit_ne (hu _ hx)) e)
  have hs : P.image (fun z => x/z)⊆P/P := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact div_mem_div hx hz
  rw [←sum_image (f:=fun g => 1-(g^j).re) hi]
  refine sum_le_sum_of_subset_of_nonneg hs fun g hg _ => sub_nonneg.mpr ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hg
  exact (Complex.re_le_norm _).trans (by simp [hu _ ha,hu _ hb])

theorem defect_re (hu : UnitSet P) (hj : 4*defect (P/P) j<(P.card:ℝ)) (hx : x∈P) (hy : y∈P) :
    0<((x/y)^j).re := by
  have hi := sum_le_sum fun z hz => defect_triangle (hu _ hx) (hu _ hy) (hu z hz) j
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at hi
  have hm : 0<(P.card:ℝ) := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  by_contra! hh
  linarith [mul_nonpos_of_nonneg_of_nonpos hm.le hh,defect_row hu hx j,defect_row hu hy j]

theorem compress : ∃ C : ℕ, 1≤C ∧ ∀ P : Finset ℂ, UnitSet P → P.Nonempty →
    (codes P).card≤3*P.card → ∀ t : ℕ, InOrbit P t → C*P.card<t →
      ∃ j, 0<j ∧ j<t ∧ ∀ x∈P, ∀ y∈P, 0<((x/y)^j).re := by
  obtain ⟨C,hC,hp⟩ := slow_power
  refine ⟨2*C,by omega,?_⟩
  intro P hu hn hm t ho hl
  have ht : 0<t := by omega
  obtain ⟨l,hb,hg⟩ := hp P hu hn hm
  have hq := quot_roots hu ht ho
  have h1 := quot_identity hu hn
  obtain ⟨j,hj,hjt,hd⟩ := frequency ht (pow_roots ht hq (l+1)) hq h1 hg
    ⟨1,one_mem_pow h1⟩ ((Nat.mul_le_mul_left 2 hb).trans_lt (by rwa [←mul_assoc]))
    (quot_growth hu hn hm).1 (card_pos.mpr hn)
  exact ⟨j,hj,hjt,fun _ hx _ hy => defect_re hu hd hx hy⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
