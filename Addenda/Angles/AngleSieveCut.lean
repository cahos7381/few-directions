module

public import Addenda.Angles.AngleSieveGauge

/-!
# A small weak summand at every integral point above the grid bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Matrix
variable {X Y q : Fin (n+1) → ℤ} {D : ℤ} {S : Finset (Fin (n+1) → ℤ)}

def price (D : ℤ) (q : Fin (n+1) → ℤ) := Pi.single 0 D - (2:ℤ)^n • q

theorem price_test :
    0<up (price D q) ⬝ᵥ up X ↔ (2:ℝ)^n*(up q ⬝ᵥ up X)<(D:ℝ)*(X 0:ℝ) := by
  rw [price,up_sub,sub_dotProduct,up_coord,single_dotProduct,up_scale,smul_dotProduct,
    smul_eq_mul,sub_pos,Int.cast_pow,Int.cast_ofNat]
  rfl

theorem price_good (hg : controls S X q D)
    (hx : ((n:ℤ)+1)*2^n<X 0) : 0<up (price D q) ⬝ᵥ up X := by
  apply price_test.mpr
  have ht : ((n:ℝ)+1)*2^n<(X 0:ℝ) := by exact_mod_cast hx
  have hd : 0<(D:ℝ) := by exact_mod_cast hg.1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg.2.1 (by positivity))
  rw [Nat.cast_add,Nat.cast_one]
  convert mul_lt_mul_of_pos_left ht hd using 1
  ring

theorem price_cut (hg : controls S X q D)
    (hy : accepts S Y) (hb : |Y 0|≤(2:ℤ)^n) (hp : 0<up (price D q) ⬝ᵥ up Y) :
    0<Y 0 ∧ Y 0≤(2:ℤ)^n ∧ ∀ p∈S,0<up p ⬝ᵥ up X → up p ⬝ᵥ up Y < up p ⬝ᵥ up X := by
  have hd : 0<(D:ℝ) := by exact_mod_cast hg.1
  obtain ⟨hn,hh⟩ := hg.2.2 Y hy
  have ht := price_test.mp hp
  have he : 0<(Y 0:ℝ) := pos_of_mul_pos_right
    ((mul_nonneg (by positivity) hn).trans_lt ht) hd.le
  have hw := (le_abs_self _).trans hb
  refine ⟨by exact_mod_cast he,hw,hh ?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(2:ℝ)^n)
  rw [mul_comm _ (D:ℝ)]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) hd.le)

def remainderSigns (X Z : Fin (n+1) → ℤ) :=
  ∀ p∈rows n, 0≤up p ⬝ᵥ up X ↔ 0≤up p ⬝ᵥ up Z

theorem cut_signs (hy : accepts (activeRows (rows n) (up X)) Y)
    (hh : ∀ p∈activeRows (rows n) (up X),0<up p ⬝ᵥ up X → up p ⬝ᵥ up Y < up p ⬝ᵥ up X) :
    remainderSigns X (X-Y) := by
  intro p hp
  have hn := signed_row hp
  rw [up_sub,dotProduct_sub]
  constructor
  · intro h
    rcases h.eq_or_lt with he|he
    · have hj := hy (-p) (mem_filter.mpr ⟨hn,by rw [up_neg,neg_dotProduct,←he];simp⟩)
      rw [up_neg,neg_dotProduct] at hj
      linarith
    exact sub_nonneg.mpr (hh p (mem_filter.mpr ⟨hp,h⟩) he).le
  intro h
  by_contra! he
  have hv : 0<up (-p) ⬝ᵥ up X := by rw [up_neg,neg_dotProduct];linarith
  have hj := hh _ (mem_filter.mpr ⟨hn,hv.le⟩) hv
  rw [up_neg,neg_dotProduct,neg_dotProduct] at hj
  linarith

theorem cut (hx : ((n:ℤ)+1)*2^n<X 0) :
    ∃ Y : Fin (n+1) → ℤ,0<Y 0 ∧ Y 0≤(2:ℤ)^n ∧
      accepts (activeRows (rows n) (up X)) Y ∧ remainderSigns X (X-Y) := by
  have hd := positive_axes (up X) (rows n) axis_row (fun i => signed_row (axis_row i))
  obtain ⟨q,D,hg⟩ := gauge (X:=X) hd (fun _ hp => (mem_filter.mp hp).2)
  obtain ⟨Y,hb,hp,hh⟩ := weak (price_good hg hx)
  have hy : accepts (activeRows (rows n) (up X)) Y := fun p h =>
    hh p (mem_filter.mp h).1 (mem_filter.mp h).2
  obtain ⟨hn,hl,hs⟩ := price_cut hg hy hb hp
  exact ⟨Y,hn,hl,hy,cut_signs hy hs⟩

end AngleSieve

end Directions
