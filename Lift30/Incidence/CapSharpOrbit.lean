/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpBounds
public import Lift30.Incidence.ArbitrarySix

/-!
# Rotation orbits of one exceptional pair

All links between points of the orbit are old polygon directions.
The single-pair line bounds are preserved by the rotations.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {h k d B : ℕ} {p q x y : ℂ} {T : Finset ℂ}

structure Seed (h : ℕ) (p : ℂ) (B d : ℕ) : Prop where
  wheel : Wheel.Valid h p
  cap : LineBound (Twin.config h p) B
  centered : LineBound (Wheel.points h p) 3
  cost : (lines (Wheel.points h p)).card+d ≤ 2*h
  two : 2 ≤ B

namespace Seed

theorem conic (g : Seed h p B d) : General (layer h p) := by
  have hg := g.wheel.unit.general.image_affine (multiplyBy p g.wheel.nz)
  exact hg

theorem norm (g : Seed h p B d) (hx : x ∈ layer h p) : ‖x‖ = ‖p‖ := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [norm_mul,g.wheel.unit _ hu,mul_one]

theorem nz (g : Seed h p B d) (hx : x ∈ layer h p) : x ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr g.wheel.nz).trans_eq (g.norm hx).symm)

theorem disjoint (g : Seed h p B d) : Disjoint (layer h p) (roots h) :=
  disjoint_left.mpr fun _ hx hy => g.wheel.off ((g.norm hx).symm.trans (g.wheel.unit _ hy))

theorem opposite (g : Seed h p B d) (hx : x ∈ layer h p) : -x ∈ layer h p := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨-u,Moving.neg_root g.wheel.pos g.wheel.even hu,mul_neg ..⟩

theorem old (g : Seed h p B d) (hx : x ∈ layer h p) (hy : y ∈ layer h p) (hn : x ≠ y) :
    code (x-y) ∈ roots h := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have he : u ≠ v := fun h => hn (h ▸ rfl)
  rw [←mul_sub,code_mul,code_chord (g.wheel.unit _ hu) (g.wheel.unit _ hv) he]
  exact mul_mem_roots g.wheel.pos g.wheel.axis
    (Moving.neg_root g.wheel.pos g.wheel.even (mul_mem_roots g.wheel.pos hu hv))

theorem rotate (g : Seed h p B d) (hx : x ∈ layer h p) : Seed h x B d := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have hu' := g.wheel.unit _ hu
  let F := multiplyBy u (unit_ne hu')
  have h₁ : (roots h).image F = roots h := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ F.injective).ge
    exact image_subset_iff.mpr (fun _ hx => mul_mem_roots g.wheel.pos hu hx)
  have h₂ : (Twin.config h p).image F = Twin.config h (p*u) := by
    rw [Twin.config,image_insert,image_insert,h₁]
    simp [Twin.config,F,mul_comm]
  have h₃ : (Wheel.points h p).image F = Wheel.points h (p*u) := by
    change (insert 0 (Twin.config h p)).image F = insert 0 (Twin.config h (p*u))
    rw [image_insert,h₂]
    simp [F]
  have hv : Wheel.Valid h (p*u) := by
    refine ⟨g.wheel.big,g.wheel.even,mul_ne_zero g.wheel.nz (unit_ne hu'),?_,?_⟩
    · rw [norm_mul,hu',mul_one]
      exact g.wheel.off
    rw [code_mul,code_unit hu',sq]
    exact mul_mem_roots g.wheel.pos g.wheel.axis (mul_mem_roots g.wheel.pos hu hu)
  refine ⟨hv,?_,?_,?_,g.two⟩
  · rw [←h₂]
    exact g.cap.image_affine F
  · rw [←h₃]
    exact g.centered.image_affine F
  rw [←h₃,card_lines_affine]
  exact g.cost

def incident (h : ℕ) (x y : ℂ) : Prop :=
  ∃ z ∈ roots h, Collinear ℝ ({x,y,z} : Set ℂ)

theorem incident_comm (ht : incident h x y) : incident h y x := by
  obtain ⟨z,hz,hc⟩ := ht
  exact ⟨z,hz,by rwa [Set.insert_comm]⟩

theorem incident_neg (g : Seed h p B d) (ht : incident h x y) : incident h (-x) (-y) := by
  obtain ⟨z,hz,hc⟩ := ht
  refine ⟨-z,Moving.neg_root g.wheel.pos g.wheel.even hz,?_⟩
  obtain ⟨a,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨-a,-v,?_⟩
  intro w hw
  have hu : -w ∈ ({x,y,z} : Set ℂ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl|rfl|rfl <;> simp
  obtain ⟨t,ht⟩ := hv _ hu
  change -w = t • v + a at ht
  exact ⟨t,by change w = t • (-v) + -a;simpa [neg_add,add_comm] using congrArg Neg.neg ht⟩

def banned (h : ℕ) (p x : ℂ) := ((layer h p).erase x).filter (incident h x)

/-- Each old fan direction through x hits at most one other orbit point. -/
theorem few (g : Seed h p B d) (hx : x ∈ layer h p) : (banned h p x).card ≤ 14 := by
  have v := (g.rotate hx).wheel
  have hu : banned h p x ⊆ (layer h p).erase x := filter_subset ..
  have hs : (banned h p x).image (fan x) ⊆ (Wheel.ends h x).image (fan x) := by
    apply image_subset_iff.mpr
    intro y hy
    obtain ⟨hy,z,hz,hc⟩ := mem_filter.mp hy
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    have ho : x ≠ z := fun e => disjoint_left.mp g.disjoint hx (e.symm ▸ hz)
    have he : fan x y = fan x z := (collinear_iff_code hn.symm ho).mp hc
    refine mem_image.mpr ⟨z,(v.end_iff hz).mpr ?_,he.symm⟩
    rw [←he]
    exact g.old hy hx hn
  have hc := (card_le_card hs).trans card_image_le
  rw [card_image_of_injOn ((g.conic.fan_injective hx (erase_subset ..)
    (notMem_erase _ _)).mono (coe_subset.mpr hu))] at hc
  exact hc.trans (Fu.all_bound v.pos v.nz v.off)

end Seed
end Directions.BandGap.Lift.CapSharp
