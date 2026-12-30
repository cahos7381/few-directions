/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowExact

/-!
# The radial cost of a single rational-angle class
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



theorem common_power {v : ℂ} (hs : ∀ x∈A, ∃ h : ℕ, 0<h ∧ x^h=v^h) :
    ∃ h : ℕ, 0<h ∧ ∀ x∈A, x^h=v^h := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert a A _ ih =>
    obtain ⟨k,hk,ha⟩ := hs a (mem_insert_self ..)
    obtain ⟨j,hj,h⟩ := ih (fun _ hx => hs _ (mem_insert_of_mem hx))
    refine ⟨k*j,Nat.mul_pos hk hj,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [pow_mul,pow_mul,ha]
    rw [mul_comm k j,pow_mul,pow_mul,h _ hx]

theorem pure_orbit (hu : UnitSet A) (hn : A.Nonempty) (hs : ∀ x∈A, φ x=α) :
    ∃ h, 0<h ∧ InOrbit A h := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨h,hh,hv⟩ := common_power (A:=A) (v:=a)
    (fun x hx => (phase_eq (hu _ hx) (hu _ ha)).mp ((hs _ hx).trans (hs _ ha).symm))
  exact ⟨h,hh,fun _ hx _ hy => (hv _ hx).trans (hv _ hy).symm⟩

theorem radial_collision (hu : UnitSet A) (ho : InOrbit A (2*t))
    (hn : x^t≠y^t) (hz : z∈A)
    (hx : x*z∈radial A) (hy : y*z∈radial A) : False := by
  obtain ⟨u,hu',hp⟩ := mem_image.mp hx
  obtain ⟨v,hv',hq⟩ := mem_image.mp hy
  apply hn
  apply mul_right_cancel₀ (pow_ne_zero t (unit_ne (hu _ hz)))
  rw [←mul_pow,←mul_pow,←hp,←hq,neg_pow (u^2),neg_pow (v^2),←pow_mul,←pow_mul,ho _ hu' _ hv']

theorem off_radial (hu : UnitSet A) (hx : x∈A) (hs : X⊆A)
    (hn : ∀ z∈X, x*z∉radial A) : X.card ≤ (halo A \ radial A).card+1 := by
  have hl : X ⊆ insert x (X.erase x) := by intro z hz;by_cases he : z=x <;> simp [he,hz]
  have := (card_le_card hl).trans (card_insert_le ..)
  have h : (X.erase x).card ≤ (halo A \ radial A).card := by
    refine card_le_card_of_injOn (x*·) ?_ ((mul_right_injective₀ (unit_ne (hu _ hx))).injOn)
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
    exact mem_sdiff.mpr ⟨mem_union_left _ (included hu hx (hs h₂) h₁.symm),hn _ h₂⟩
  omega

theorem radial_halves (hu : UnitSet A) (ha : AntipodeFree A) (ho : InOrbit A (2*t))
    (hx : x∈A) (hy : y∈A) (hn : x^t≠y^t) : 3*A.card ≤ 2*(halo A).card+2 := by
  let W := fun z => x*z∈radial A
  have h₁ := off_radial (X:=A.filter W) hu hy (filter_subset ..) (fun _ hz he =>
    radial_collision hu ho hn (mem_filter.mp hz).1 (mem_filter.mp hz).2 he)
  have h₂ := off_radial (X:=A.filter (fun z => ¬W z)) hu hx (filter_subset ..)
    (fun _ hz => (mem_filter.mp hz).2)
  have h₃ := card_filter_add_card_filter_not (s:=A) W
  have h₄ := card_sdiff_add_card_eq_card (show radial A⊆halo A from subset_union_right ..)
  rw [radial_card ha] at h₄
  omega

theorem single_cost (hu : UnitSet A) (ha : AntipodeFree A) (hn : A.Nonempty)
    (hs : ∀ x∈A, φ x=α) : 3*A.card ≤ 2*(halo A).card+2 := by
  have he := pure_orbit hu hn hs
  let h := Nat.find he
  have hh : 0<h := (Nat.find_spec he).1
  have ho : InOrbit A h := (Nat.find_spec he).2
  rcases Nat.even_or_odd h with h₁|h₁
  · obtain ⟨t,ht⟩ := h₁
    have h' : ¬InOrbit A t := fun hv => Nat.find_min he (show t<h by omega) ⟨by omega,hv⟩
    unfold InOrbit at h'
    push Not at h'
    obtain ⟨x,hx,y,hy,hxy⟩ := h'
    exact radial_halves hu ha (by rwa [show 2*t=h by omega]) hx hy hxy
  have hc := ho.filled_card hu hh hn
  have := free_radius hu ha hn hh h₁ (by rw [hc];have := card_pos.mpr hn;omega)
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
