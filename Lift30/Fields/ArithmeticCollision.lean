/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticRadialGap

/-!
# The exact collision count for quotienting by an extreme ratio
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



def overlap (A B : Finset ℂ) (c : ℂ) := A.filter (fun x => c*x∈B)

theorem span_rows (o : Rows P A M B α β) (ha : a∈A) (hb : b∈B) : Span P a b := by
  refine ⟨o.unit,o.subA ha,o.subB hb,?_,?_⟩
  · rw [o.low _ ha,o.high _ hb];exact o.less
  intro x hx
  rw [o.low _ ha,o.high _ hb]
  exact ⟨(o.first_only hx).1,(o.last_only hx).1⟩

theorem outside_overlap (o : Rows P A M B α β) (ha : a∈A) (hb : b∈B)
    (hx : x∈P \ overlap A B (b/a)) (hy : y∈P) (hxy : φ x≤φ y)
    (he : proj (b/a) (x/a)=proj (b/a) (y/a)) : x=y := by
  have hf := span_rows o ha hb
  have hn := (hf.normalized).step
  have hu := (o.unit _ (mem_sdiff.mp hx).1)
  have hv := o.unit _ hy
  have ha' := unit_ne hf.start
  have hx' : ‖x/a‖=1 := by rw [norm_div,hu,hf.start,div_one]
  have hy' : ‖y/a‖=1 := by rw [norm_div,hv,hf.start,div_one]
  have h₁ := (o.first_only (mem_sdiff.mp hx).1).1
  have h₂ := (o.last_only hy).1
  by_cases hd : φ y-φ x < β-α
  · have h := hf.strict
    rw [o.low _ ha,o.high _ hb] at h
    apply (div_left_inj₀ ha').mp
    apply narrow hn hx' hy' _ _ he <;>
      rw [phase_div hu hf.start,phase_div hv hf.start,phase_div (o.unB _ hb) hf.start,
        o.low _ ha,o.high _ hb] <;> linarith
  have h₃ := (o.first_only (mem_sdiff.mp hx).1).2 (by linarith)
  have h₄ := (o.last_only hy).2 (by linarith)
  have h₅ : proj (b/a) (b/a*(x/a))=proj (b/a) (y/a) := by
    rw [proj_mul (unit_ne hn) (unit_ne hx'),proj_self _ (unit_ne hn),one_mul (proj (b/a) (x/a)),he]
  have h₆ : φ (b/a*(x/a))=φ (y/a) := by
    rw [phase_mul hn hx',phase_div hu hf.start,phase_div hv hf.start,
      phase_div (o.unB _ hb) hf.start,o.low _ h₃,o.high _ h₄,o.low _ ha,o.high _ hb]
    ring
  have h₇ := hf.normalized.pos
  have h₈ := narrow hn (by rw [norm_mul,hn,hx',one_mul]) hy'
    (by linarith) (by linarith) h₅
  rw [←mul_div_assoc,div_left_inj₀ ha'] at h₈
  exact ((mem_sdiff.mp hx).2 (mem_filter.mpr ⟨h₃,h₈.symm ▸ h₄⟩)).elim

theorem collision_bound (o : Rows P A M B α β) (ha : a∈A) (hb : b∈B) :
    P.card≤(points (normed P a) (b/a)).card+(overlap A B (b/a)).card := by
  have hs : overlap A B (b/a)⊆P := (filter_subset ..).trans o.subA
  rw [←card_sdiff_add_card_eq_card hs]
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun x => proj (b/a) (x/a))
  · intro x hx
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_sdiff.mp hx).1)
  intro x hx y hy he
  rcases le_total (φ x) (φ y) with hl|hl
  · exact outside_overlap o ha hb hx (mem_sdiff.mp hy).1 hl he
  exact (outside_overlap o ha hb hy (mem_sdiff.mp hx).1 hl he.symm).symm

theorem collision_pack (o : Rows P A M B α β) (ha : a∈A) (hb : b∈B)
    (hd : 2*(codes P).card+3*(overlap A B (b/a)).card+14≤5*P.card) :
    ∃ w h k, Packed P a w h k := by
  have hf := span_rows o ha hb
  have hr := hf.normalized
  have hu : Small (points (normed P a) (b/a)) (labels (normed P a) (b/a)) := by
    refine ⟨mem_image.mpr ⟨1,hr.first,proj_one _⟩,?_,?_⟩
    · intro x hx y hy hne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨u*v,included hr.unit hu hv (ne_of_apply_ne _ hne),
        proj_mul (unit_ne (hr.unit _ hu)) (unit_ne (hr.unit _ hv))⟩
    have ht := hr.image_loss
    rw [normed_card (unit_ne hf.start),normed_count (unit_ne hf.start),prod_card] at ht
    have := collision_bound o ha hb
    omega
  obtain ⟨w,h,k,hp⟩ := (show Short (normed P a) (b/a) from ⟨hr,hu⟩).packed
  exact ⟨_,_,_,hp.normed_of hf.start hf.first⟩

end Directions.BandGap.Lift.Drop.Gram.Window
