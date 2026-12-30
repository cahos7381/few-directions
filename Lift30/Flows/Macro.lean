module

public import Lift30.Flows.Midpoint

/-! # Rigidity of the macroscopic secant identity

On the product of a position interval with any set of at least three
velocities of modulus at most one, bounded marks satisfying the infinitesimal
secant identity force the time perturbation to be quadratic. No smoothness or
measurability of any of the functions is assumed.
-/

@[expose] public section

namespace Lift30

/-- The position variable is the first input to each of the two marks. -/
structure MacroBox (S : Set ℝ) (A B : ℝ → ℝ → ℝ) (F : ℝ → ℝ) : Prop where
  speed : ∀ v ∈ S, |v| ≤ 1
  bounded : ∃ M : ℝ, ∀ x v, |x| ≤ 4 → v ∈ S → |A x v| ≤ M ∧ |B x v| ≤ M
  secant : ∀ x y v w t, |x| ≤ 4 → |y| ≤ 4 → v ∈ S → w ∈ S → v ≠ w →
    |t| < 3/2 → x-y = t*(v-w) →
    B x v - B y w - t*(A x v - A y w) = (v-w)*F t

namespace MacroBox

variable {S : Set ℝ} {A B : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
variable (H : MacroBox S A B F)
variable {v w z x y t : ℝ}

include H

theorem speed_gap (hv : v ∈ S) (hw : w ∈ S) : |v-w| ≤ 2 := by
  linarith only [abs_sub v w, H.speed v hv, H.speed w hw]

theorem position_bound (hv : v ∈ S) (hw : w ∈ S) (ht : |t| < 3/2) :
    |t*(v-w)| ≤ 4 := by
  rw [abs_mul]
  have h := mul_le_mul ht.le (H.speed_gap hv hw) (abs_nonneg _) (by norm_num)
  linarith

theorem same_position (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) (hx : |x| ≤ 4) :
    B x v - B x w = (v-w)*F 0 := by
  have he := H.secant x x v w 0 hx hx hv hw hne (by norm_num) (by ring)
  simpa using he

/-- Swapping the two velocities while fixing the positions negates the time.
Adding the two signed identities eliminates the position marks. -/
theorem pair_step (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (ht : |t| < 3/2) (he : x-y = t*(v-w)) :
    t*((A x v + A x w) - (A y v + A y w)) =
      (v-w)*(2*F 0 - F t - F (-t)) := by
  have he' : x-y = (-t)*(w-v) := by linarith only [he]
  have e₁ := H.secant x y v w t hx hy hv hw hne ht he
  have e₂ := H.secant x y w v (-t) hx hy hw hv hne.symm (by rwa [abs_neg]) he'
  linarith only [e₁,e₂,H.same_position hv hw hne hx,H.same_position hv hw hne hy]

omit H in
private theorem small_step {u : ℝ} (hne : v ≠ w) (hu : |u| ≤ |v-w|) :
    |u/(v-w)| < 3/2 := by
  rw [abs_div]
  exact ((div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hu).trans_lt (by norm_num)

theorem pair_midpoint (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (x u : ℝ) (hp : |x+u| ≤ 4) (hm : |x-u| ≤ 4) (hu : |u| ≤ |v-w|) :
    (A (x+u) v + A (x+u) w) + (A (x-u) v + A (x-u) w) =
      2*(A x v + A x w) := by
  by_cases hz : u = 0
  · rw [hz,add_zero,sub_zero]; ring
  have hx := abs_midpoint_le hp hm
  have ht := small_step hne hu
  have he := div_mul_cancel₀ u (sub_ne_zero.mpr hne)
  have e₁ := H.pair_step hv hw hne hp hx ht (by rw [he]; ring)
  have e₂ := H.pair_step hv hw hne hx hm ht (by rw [he]; ring)
  apply mul_left_cancel₀ (div_ne_zero hz (sub_ne_zero.mpr hne))
  linarith only [e₁,e₂]

/-- Evaluate the slope at time one. In particular it is the same for every
unordered pair of velocities. -/
theorem pair_affine (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) (hx : |x| ≤ 4) :
    A x v + A x w = A 0 v + A 0 w + (2*F 0 - F 1 - F (-1))*x := by
  obtain ⟨M,hM⟩ := H.bounded
  have hb : ∀ y, |y| ≤ 4 → |A y v + A y w| ≤ M+M := by
    intro y hy
    exact (abs_add_le _ _).trans (add_le_add (hM y v hy hv).1 (hM y w hy hw).1)
  obtain ⟨p,hp⟩ := affine_of_local_midpoint (fun y => A y v + A y w) (by norm_num : (0:ℝ) < 4)
    (abs_pos.mpr (sub_ne_zero.mpr hne)) hb (H.pair_midpoint hv hw hne)
  have hx' : |v-w| ≤ 4 := (H.speed_gap hv hw).trans (by norm_num)
  have hz := H.pair_step hv hw hne hx' (by norm_num : |(0:ℝ)| ≤ 4)
    (by norm_num : |(1:ℝ)| < 3/2) (by ring)
  have hs : p = 2*F 0 - F 1 - F (-1) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linarith only [hp (v-w) hx', hz]
  rw [← hs]
  exact hp x hx

theorem velocity_affine (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) (hx : |x| ≤ 4) :
    A x v = A 0 v + ((2*F 0 - F 1 - F (-1))/2)*x := by
  linarith only [H.pair_affine hv hw hvw hx, H.pair_affine hv hz hvz hx,
    H.pair_affine hw hz hwz hx]

theorem position_step (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (ht : |t| < 3/2) (he : x-y = t*(v-w)) :
    B x v - B y v = (v-w)*(F t-F 0) +
      t*(A 0 v - A 0 w + ((2*F 0 - F 1 - F (-1))/2)*(t*(v-w))) := by
  have he₀ := H.secant x y v w t hx hy hv hw hvw ht he
  rw [H.velocity_affine hv hw hz hvw hvz hwz hx,
    H.velocity_affine hw hv hz hvw.symm hwz hvz hy] at he₀
  rw [← he]
  linarith only [he₀, H.same_position hv hw hvw hy]

theorem position_affine (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    ∃ q : ℝ, ∀ x, |x| ≤ 4 → B x v = B 0 v + q*x := by
  obtain ⟨M, hM⟩ := H.bounded
  apply affine_of_local_midpoint (fun x => B x v) (by norm_num : (0:ℝ) < 4)
    (abs_pos.mpr (sub_ne_zero.mpr hvw)) (fun x hx => (hM x v hx hv).2)
  intro x u hp hm hu
  have hx := abs_midpoint_le hp hm
  have ht := small_step hvw hu
  have he := div_mul_cancel₀ u (sub_ne_zero.mpr hvw)
  have e₁ := H.position_step hv hw hz hvw hvz hwz hp hx ht (by rw [he]; ring)
  have e₂ := H.position_step hv hw hz hvw hvz hwz hx hm ht (by rw [he]; ring)
  linarith only [e₁,e₂]

/-- All times strictly between -3/2 and 3/2 are realized by positions in
the box for the one selected pair. -/
theorem quadratic (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    ∃ a b c : ℝ, ∀ t, |t| < 3/2 → F t = a + b*t + c*t^2 := by
  obtain ⟨q,hq⟩ := H.position_affine hv hw hz hvw hvz hwz
  refine ⟨F 0, q-(A 0 v - A 0 w)/(v-w), -((2*F 0 - F 1 - F (-1))/2), ?_⟩
  intro t ht
  have hx := H.position_bound hv hw ht
  have he := H.position_step hv hw hz hvw hvz hwz hx
    (by norm_num : |(0:ℝ)| ≤ 4) ht (by ring)
  rw [hq _ hx] at he
  have hd := sub_ne_zero.mpr hvw
  field_simp
  linarith only [he]

end MacroBox

end Lift30
