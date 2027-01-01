/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMetric
public import Profile31.Mahler.AQLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize.Mix

open IntermediateField
open scoped Pointwise Topology

variable {K : Type*} [Field K] [NumberField K] {φ : Emb K} {r : K}
variable {u x y : ℂ} {m H c : ℕ} {R : ℝ}

def small (φ : Emb K) (r : K) (R : ℝ) := {x : ℂ | Window φ r R x}

theorem nested (hr : r≠0) (hx : x∈small φ r R) : (φ r)⁻¹*x∈small φ r R := by
  apply Window.contract hr (n:=1)
  rwa [pow_one,mul_inv_cancel_left₀ ((map_ne_zero φ).mpr hr)]

theorem push (hr : r≠0) (hx : x∈digits H (φ r) m)
    (hy : y∈small φ r (radius H m)) :
    ((φ r)^m)⁻¹*(y+x)∈small φ r (3*radius H m) := by
  have hc : Window φ r (radius H m) (((φ r)^m)⁻¹*y) := by
    apply Window.contract hr (n:=m)
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ ((map_ne_zero φ).mpr hr))]
  rw [mul_add,←div_eq_inv_mul x]
  have h0 : 0≤radius H m := by unfold radius; positivity
  exact (hc.add (digits_lift hr hx).1).mono (by linarith)

theorem double {z : ℂ} (hx : x-y∈small φ r R - small φ r R)
    (hz : x-z∈small φ r R - small φ r R) :
    Window φ r (R+R+(R+R)) (y-z) := by
  obtain ⟨a,ha,b,hb,h⟩ := Set.mem_sub.mp hx
  obtain ⟨c,hc,d,hd,h'⟩ := Set.mem_sub.mp hz
  have he := (Window.sub hc hd).sub (Window.sub ha hb)
  rwa [h,h',sub_sub_sub_cancel_left] at he

/-- Each fixed digit has polynomially many possible partners at scale 2R.
The pairwise separation needed for packing is tested at 4R. -/
theorem pack (hr : r≠0) (hm : 0<m) (x : ℂ) :
    ((digits H (φ r) m).filter fun y =>
      x-y∈small φ r (radius H m) - small φ r (radius H m)).card ≤
        (m+1)^exponent K (4*H) := by
  let T := (digits H (φ r) m).filter fun y =>
    x-y∈small φ r (radius H m) - small φ r (radius H m)
  have hn : (φ r)^m≠0 := pow_ne_zero _ ((map_ne_zero φ).mpr hr)
  let F : ℂ → ℂ := fun y => y/(φ r)^m
  have hi : Function.Injective F := fun _ _ h => (div_left_inj₀ hn).mp h
  have hs : T.image F ⊆ offsets (φ r) (4*H) m :=
    image_subset_image ((filter_subset ..).trans (Height.alphabet_mono (by omega)))
  change T.card ≤ _
  rw [←card_image_of_injective _ hi]
  apply sparse hr hm hs
  intro a ha b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  have he := double (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hh : radius (4*H) m = radius H m + radius H m + (radius H m+radius H m) := by
    unfold radius
    push_cast
    ring
  rw [hh,mul_sub,show F y=y/(φ r)^m from rfl,show F z=z/(φ r)^m from rfl,
    mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
  exact he

end LocalSize.Mix

end ComplexGap


end Directions.Critical
