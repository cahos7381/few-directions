module

public import Directions.Staircase.Stair28Ends

/-!
# Transfer of totient bounds to every layer count
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {α x r a b δ : ℝ} {f : ℕ → ℕ} {F : Class}

def Law (f : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Optimal n (budget α n) (f n)

def scaled (f : ℕ → ℕ) (n : ℕ) := loglog n * f n / n

def sequence (F : Class) (α : ℝ) (n : ℕ) := least F n (budget α n)

theorem lawConvex (ha : 1≤α) (hb : α<2) : Law (sequence ConvexCount α) α := by
  filter_upwards [enough ha hb,eventually_ge_atTop 60000000000000] with n hm hn
  exact (solve inclConvex (redConvex hn hm) (by omega) (fit ha) hm).2

theorem lawBroad (ha : 1≤α) (hb : α<2) : Law (sequence BroadCount α) α := by
  filter_upwards [enough ha hb,eventually_ge_atTop 60000000000000] with n hm hn
  exact (solve inclBroad (redBroad hn hm) (by omega) (fit ha) hm).2

theorem lawField (ha : 1≤α) (hb : α<69880/45961) :
    Law (fun n => degree n (budget α n)) α := by
  obtain ⟨N,H⟩ := redFrame hb
  filter_upwards [enough ha (by linarith : α<2),eventually_ge_atTop (N+1)] with n hm hn
  exact (solve inclField (H n _ (by omega) (ceiling ha)).field (by omega) (fit ha) hm).2

theorem lawFrame (ha : 1≤α) (hb : α<69880/45961) :
    Law (sequence FrameCount α) α := by
  obtain ⟨N,H⟩ := redFrame hb
  filter_upwards [enough ha (by linarith : α<2),eventually_ge_atTop (N+1)] with n hm hn
  exact (solve inclFrame (H n _ (by omega) (ceiling ha)) (by omega) (fit ha) hm).2

def value (n h : ℕ) := (loglog n * phiRatio h) * h / (2*n)

theorem scaled_eq (hn : 0<n) (hh : 0<h) (he : 2*f n=h.totient) :
    scaled f n = value n h := by
  have hd : (2:ℝ)*f n=h.totient := by exact_mod_cast he
  rw [scaled,value,mul_assoc,phiRatio_mul hh,←hd]
  field_simp

theorem Optimal.upper (ho : Optimal n M (f n)) (hn : 0<n)
    (hL : 0≤loglog n) (hw : Allowed n M t) :
    scaled f n ≤ value n t := by
  obtain ⟨h,_,he,hmin⟩ := ho
  have ht : 0<t := by
    obtain ⟨j,_,hj,_⟩ := hw
    by_contra! e
    rw [show t=0 by omega,mul_zero] at hj
    omega
  have hpol : (2:ℝ)*f n≤t.totient := by
    exact_mod_cast he.le.trans (hmin _ hw)
  rw [scaled,value,mul_assoc,phiRatio_mul ht,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hpol (show 0≤(n:ℝ)*loglog n by positivity)]

theorem lower (hx : 0<x) (hr : r<κ*x/2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, x*n≤t → t≤2*n → r<value n t := by
  have hl : max 0 (2*r/x) < κ := max_lt (Real.exp_pos _) ((div_lt_iff₀ hx).mpr (by linarith))
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  have ha0 := (le_max_left ..).trans_lt ha
  have hr' := (div_lt_iff₀ hx).mp ((le_max_right ..).trans_lt ha)
  filter_upwards [eventually_ge_atTop 1,mertens_input.lower ha0.le ha'] with n hn hu
  intro t ht hs
  have ht' : 0<(t:ℝ) := (show 0<x*n by positivity).trans_le ht
  have ht₀ : 0<t := by exact_mod_cast ht'
  rw [value,lt_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht ha0.le,
    mul_lt_mul_of_pos_right hr' (show (0:ℝ)<n by positivity),
    mul_le_mul_of_nonneg_right (hu t ht₀ hs) ht'.le]

theorem Law.upper (hf : Law f α) (hk : 0<k) (ha : edge k < α)
    (hr : κ*(1/(k:ℝ))/2<r) :
    ∀ᶠ n : ℕ in atTop, scaled f n < r := by
  let x := 1/(k:ℝ)
  have hx : 0<x := by unfold x;positivity
  have hδ := room_pos hk ha
  obtain ⟨a,hca,ha'⟩ := exists_between (show κ < 2*r/x from
    (lt_div_iff₀ hx).mpr (by unfold x;linarith))
  have ha0 := (Real.exp_pos _).trans hca
  have hd : 0<2*r/a-x := sub_pos.mpr ((lt_div_iff₀ ha0).mpr
    (by linarith [(lt_div_iff₀ hx).mp ha']))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hδ hd)
  have hroom := (lt_min_iff.mp hb').1
  have hslack : a*(x+b)<2*r := by
    have h := (lt_min_iff.mp hb').2
    have h' : x+b < 2*r/a := by linarith
    linarith [(lt_div_iff₀ ha0).mp h']
  filter_upwards [hf,mertens_input.near (Real.exp_pos _) hca hx hb,eventually_ge_atTop 1,
    loglog_atTop.eventually (eventually_ge_atTop 0)] with n ho he hn hL
  obtain ⟨t,ht,ht',hu⟩ := he
  have ht'' : (t:ℝ)≤(α/(2*k-1))*n := by
    apply ht'.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold x
    linarith only [hroom]
  apply (ho.upper hn hL (room hk ht ht'')).trans_lt
  rw [value,div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left ht' ha0.le,
    mul_lt_mul_of_pos_right hslack (show (0:ℝ)<n by positivity)]

end Arithmetic.Stair
end Directions
