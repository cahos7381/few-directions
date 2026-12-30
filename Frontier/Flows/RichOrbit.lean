/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichFrames

/-!
# Commutator fibers seen from the target set
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients

variable {H F : Finset Motion} {a g h f : Motion} {z : ℂ}

def radial (g : Motion) (z : ℂ) := z + (g.scale-1)⁻¹ • g.offset

theorem radial_formula (hg : g.scale ≠ 1) (he : displacement g h = displacement g f)
    (a : Motion) (z : ℂ) :
    (a*h).act z-(a*f).act z = ((a*h).scale-(a*f).scale) • radial g z := by
  have ht : (g.scale-1) • (h.offset-f.offset) = (h.scale-f.scale) • g.offset := by
    unfold displacement at he
    rw [sub_smul,one_smul,smul_sub,sub_smul]
    apply sub_eq_zero.mp
    calc
      _ = (g.scale • h.offset + g.offset - (h.scale • g.offset + h.offset)) -
        (g.scale • f.offset + g.offset - (f.scale • g.offset + f.offset)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have hs : h.offset-f.offset = (h.scale-f.scale) • (g.scale-1)⁻¹ • g.offset := by
    rw [smul_comm,←ht,inv_smul_smul₀ (sub_ne_zero.mpr hg)]
  rw [act_mul,act_mul]
  simp only [Motion.act]
  rw [add_sub_add_right_eq_sub,←smul_sub,add_sub_add_comm,←sub_smul,hs,←smul_add,scale_mul,scale_mul,
    ←mul_sub,mul_smul]
  rfl

theorem orbit_formula (hg : g.scale ≠ 1)
    (he : displacement g (a⁻¹*h) = displacement g (a⁻¹*f)) (z : ℂ) :
    h.act z - f.act z = (h.scale-f.scale) • radial g z := by
  simpa only [mul_inv_cancel_left] using radial_formula hg he a z

theorem orbit_injective (hg : g.scale ≠ 1) (hz : radial g z ≠ 0)
    (he : displacement g (a⁻¹*h) = displacement g (a⁻¹*f))
    (ht : h.act z = f.act z) : h = f := by
  have hs := (orbit_formula hg he z).symm.trans (sub_eq_zero.mpr ht)
  have hr := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hz)
  exact Motion.ext hr (add_left_cancel (by
    change h.scale • z+h.offset = f.scale • z+f.offset at ht
    rwa [hr] at ht))

def visitors (P : Finset ℂ) (F : Finset Motion) (z : ℂ) :=
  F.filter fun h => h.act z ∈ P

theorem visitor_bound (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hg : g ∈ H) (hn : g.scale ≠ 1)
    (ha : ∀ f ∈ F, a⁻¹*f ∈ H) (hl : LineBound P B) (hz : radial g z ≠ 0) :
    (visitors P F z).card ≤ B*(shifts (H^4)).card := by
  let φ := fun f : Motion => displacement g (a⁻¹*f)
  apply card_le_mul_card_image_of_maps_to (f:=φ)
    (fun f hf => displacement_mem hs hg (ha f (mem_filter.mp hf).1))
  intro x _
  let V := (visitors P F z).filter fun f => φ f = x
  have hv (f) (hf : f ∈ V) : f.act z ∈ P := (mem_filter.mp (mem_filter.mp hf).1).2
  have hφ (f) (hf : f ∈ V) (h) (hh : h ∈ V) : φ f = φ h :=
    (mem_filter.mp hf).2.trans (mem_filter.mp hh).2.symm
  have hi : Set.InjOn (fun h : Motion => h.act z) ↑V :=
    fun _ hf _ hh => orbit_injective hn hz (hφ _ hf _ hh)
  change V.card ≤ B
  rcases V.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  rw [←card_image_of_injOn hi]
  apply hl.by_diff (image_subset_iff.mpr hv) (p:=u.act z) (v:=radial g z)
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  exact ⟨f.scale-u.scale,orbit_formula hn (hφ _ hf _ hu) z⟩

theorem visit_sum (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hg : g ∈ H) (hn : g.scale ≠ 1)
    (ha : ∀ f ∈ F, a⁻¹*f ∈ H) (hl : LineBound P B) (U : Finset ℂ) :
    (∑ f ∈ F, (domain P U f).card) ≤ U.card * (B*(shifts (H^4)).card) + F.card := by
  let w := -((g.scale-1)⁻¹ • g.offset)
  let q := B*(shifts (H^4)).card
  have h (z) (_ : z ∈ U) : (visitors P F z).card ≤ q + if z=w then F.card else 0 := by
    split
    · exact (card_filter_le ..).trans (Nat.le_add_left ..)
    next h' =>
      rw [add_zero]
      exact visitor_bound hs hg hn ha hl (show radial g z ≠ 0 from
        fun h => h' (eq_neg_of_add_eq_zero_left h))
  have he : (∑ f ∈ F, (domain P U f).card) = ∑ z ∈ U, (visitors P F z).card := by
    simp only [domain,visitors,Dilations.card_as_sum]
    rw [sum_comm]
  rw [he]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq']
  exact Nat.add_le_add_left (by split <;> omega) _

end Directions.BandGap.Lift.Rich
