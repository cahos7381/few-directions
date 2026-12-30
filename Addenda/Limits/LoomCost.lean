module

public import Addenda.Limits.LoomNested

/-!
Scalar recurrence for the multi-scale incidence estimate. The path
comparison below is independent of the geometric source of the estimates.
-/

@[expose] public section
noncomputable section

namespace Directions.Wiring.Sectors
namespace BucketCost

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def phi (z : R) := max (z/3) (z/6)

def next (u h z : R) := max 0 (2*u/3+phi (h-z))

def shifted (U : R → R) (z : R) : R → R := fun h => next (U h) h z

def run (U : R → R) : List R → R
  | [] => 2*U 1
  | h::t => U h + run (shifted U (h+U h)) t

def charge (v : R) (scales : List R) := run (fun h => v*h) scales

variable {u v a b c d e z h : R} {U V W : R → R} {t : List R}

theorem phi_mono (h : a ≤ b) : phi a ≤ phi b := by
  exact max_le_max (by linarith) (by linarith)

theorem phi_shift (h : 0 ≤ c) : phi (a+c) ≤ phi a + c/3 := by
  unfold phi
  apply max_le
  · linarith only [le_max_left (a/3) (a/6)]
  linarith only [le_max_right (a/3) (a/6),h]

theorem next_bound (hu : u ≤ v+e) (he : 0 ≤ e) :
    next u h a ≤ next v h b + 2*e/3 + max 0 (b-a)/3 := by
  have h₀ : 0 ≤ max (0:R) (b-a) := le_max_left _ _
  have h₁ : h-a ≤ h-b+max 0 (b-a) := by linarith only [le_max_right (0:R) (b-a)]
  have hp := (phi_mono h₁).trans (phi_shift h₀)
  unfold next
  apply max_le
  · linarith only [he,h₀,le_max_left (0:R) (2*v/3+phi (h-b))]
  linarith only [hu,hp,le_max_right (0:R) (2*v/3+phi (h-b))]

inductive Path (δ : R) : (R → R) → List R → R → Prop
  | nil (U : R → R) : Path δ U [] (2*U 1)
  | cons {h z w : R} {U W : R → R} {t : List R}
      (hs : z ≤ h+U h+δ) (hw : ∀ x, W x ≤ shifted U z x+δ) (hp : Path δ W t w) :
      Path δ U (h::t) (z-h+w)

theorem path_bound {δ w : R} (hd : 0 ≤ δ) (hp : Path δ U t w)
    (he : 0 ≤ e) (hu : ∀ x, U x ≤ V x+e) :
    w ≤ run V t + 3*e + 4*(t.length:R)*δ := by
  induction hp generalizing V e with
  | nil U =>
    simp only [run,List.length_nil,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    linarith only [hu 1,he]
  | @cons h z w U W t hs hw _ ih =>
    let E := 2*e/3 + max 0 (h+V h-z)/3 + δ
    have h₀ : 0 ≤ max (0:R) (h+V h-z) := le_max_left _ _
    have hs' : z-(h+V h)+3*E ≤ 3*e+4*δ := by
      unfold E
      rcases max_choice (0:R) (h+V h-z) with hh|hh <;> rw [hh] <;>
        linarith only [hs,hu h,hd,he]
    have h₁ : ∀ x, W x ≤ shifted V (h+V h) x + E := by
      intro x
      have hh := hw x
      unfold E shifted at *
      linarith only [hh,next_bound (h:=x) (a:=z) (b:=h+V h) (hu x) he]
    have h₂ := ih (show 0 ≤ E by unfold E;linarith) h₁
    rw [run,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hs',h₂]

theorem all_paths {δ w : R} (hd : 0 ≤ δ) (hp : Path δ U t w) :
    w ≤ run U t + 4*(t.length:R)*δ := by
  simpa using path_bound (V:=U) hd hp (le_refl (0:R)) (fun x => (le_add_of_nonneg_right le_rfl))

def mainScales : List ℚ :=
  [4826/10000,6451/10000,7576/10000,8336/10000,8918/10000,
   9264/10000,9498/10000,9660/10000,9769/10000]

def basicScales : List ℚ :=
  [3942/10000,5757/10000,7096/10000,7899/10000,8604/10000,
   9075/10000,9368/10000,9567/10000,9703/10000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem main_value : charge (8/11) mainScales = 244946514163/184757760000 := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem basic_value : charge (4/5) basicScales = 355989929573/251942400000 := by
  decide +kernel

theorem next_cast (u h z : ℚ) :
    (next (R:=ℚ) u h z : R) = next (u:R) (h:R) (z:R) := by
  unfold next phi
  push_cast
  rfl

theorem run_cast (T : List ℚ) (U : ℚ → ℚ) (V : R → R) (hh : ∀ h : ℚ, (U h : R) = V h) :
    (run (R:=ℚ) U T : R) = run V (T.map (fun x : ℚ => (x:R))) := by
  induction T generalizing U V with
  | nil =>
    simp only [run,List.map_nil]
    push_cast
    simpa using congrArg ((2:R)*·) (hh 1)
  | cons h t ih =>
    rw [run,List.map_cons,run,Rat.cast_add,hh h]
    congr 1
    apply ih
    intro a
    unfold shifted
    rw [next_cast,Rat.cast_add,hh a,hh h]

theorem charge_cast (T : List ℚ) (v : ℚ) :
    (charge (R:=ℚ) v T : R) = charge (v:R) (T.map (fun x : ℚ => (x:R))) :=
  run_cast T _ _ (fun _ => Rat.cast_mul ..)

theorem main_certificate {δ w : ℝ} (hd : 0 ≤ δ)
    (hp : Path δ (fun h => 8/11*h) (mainScales.map (fun x : ℚ => (x:ℝ))) w) :
    w ≤ 244946514163/184757760000 + 36*δ := by
  have h := charge_cast (R:=ℝ) mainScales (8/11)
  rw [main_value] at h
  push_cast at h
  have hh := all_paths hd hp
  change w ≤ charge (8/11) _ + _ at hh
  rw [←h,List.length_map,show mainScales.length=9 by rfl] at hh
  norm_num at hh
  exact hh

theorem basic_certificate {δ w : ℝ} (hd : 0 ≤ δ)
    (hp : Path δ (fun h => 4/5*h) (basicScales.map (fun x : ℚ => (x:ℝ))) w) :
    w ≤ 355989929573/251942400000 + 36*δ := by
  have h := charge_cast (R:=ℝ) basicScales (4/5)
  rw [basic_value] at h
  push_cast at h
  have hh := all_paths hd hp
  change w ≤ charge (4/5) _ + _ at hh
  rw [←h,List.length_map,show basicScales.length=9 by rfl] at hh
  norm_num at hh
  exact hh

end BucketCost


end Directions.Wiring.Sectors
