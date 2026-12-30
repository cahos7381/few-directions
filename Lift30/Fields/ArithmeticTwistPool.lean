/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticFiniteRim

/-!
# The original roots and stride of a lifted packet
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

open Real (pi)
variable {ψ : ℂ → ℝ}

theorem phase_root (hh : 0<h) (hx : x∈Directions.roots h) : φ x=0 :=
  ((phase_eq (roots_unit hh hx) norm_one).mpr ⟨h,hh,by rw [(mem_roots hh).mp hx,one_pow]⟩).trans phase_one

structure Step (P : Finset ℂ) (ψ : ℂ → ℝ) (j : ℕ) (f : ℝ → ℂ) (w g : ℂ) (δ : ℝ) : Prop where
  member : g∈pool P
  slope : δ∈slopes P ψ
  factor : w=g*f δ
  unit : ‖g‖=1
  phase : φ g=0
  osc : osc δ=g^j

namespace Twisting
variable (o : Twisting P ψ j f)
include o

theorem step (hw : w∈pool (lifted P ψ f)) : ∃ g δ, Step P ψ j f w g δ := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hw
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp ha
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_mul.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  have hu' : ‖x*y‖=1 := by rw [norm_mul,o.unit _ hx,o.unit _ hy,one_mul]
  have hv' : ‖z*l‖=1 := by rw [norm_mul,o.unit _ hz,o.unit _ hl,one_mul]
  refine ⟨x*y/(z*l),ψ x+ψ y-(ψ z+ψ l),div_mem_div (mul_mem_mul hx hy) (mul_mem_mul hz hl),
    mem_sub.mpr ⟨_,add_mem_add (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    _,add_mem_add (mem_image_of_mem _ hz) (mem_image_of_mem _ hl),rfl⟩,?_,?_,?_,?_⟩
  · have he : f (ψ x+ψ y-(ψ z+ψ l))=f (ψ x+ψ y)/f (ψ z+ψ l) := by
      rw [eq_div_iff (unit_ne (o.char.unit _)),←o.char.add,sub_add_cancel]
    rw [he,div_mul_div_comm,o.char.add,o.char.add]
    simp only [twist]
    congr 1 <;> ring
  · rw [norm_div,hu',hv',div_one]
  · rw [phase_div hu' hv',phase_mul (o.unit _ hx) (o.unit _ hy),phase_mul (o.unit _ hz) (o.unit _ hl),
      o.pure _ hx _ hz,o.pure _ hy _ hl,sub_self]
  rw [show ψ x+ψ y-(ψ z+ψ l)=ψ x-ψ z+(ψ y-ψ l) by ring,osc_add,o.ratio _ hx _ hz,
    o.ratio _ hy _ hl,←mul_pow,div_mul_div_comm]

theorem undo_root (hh : 0<h) (hz : z∈Directions.roots h) (hm : z∈pool (lifted P ψ f)) :
    z∈pool P ∧ z^j=1 := by
  obtain ⟨g,δ,H⟩ := o.step hm
  have e : δ=0 := by
    have he := phase_root hh hz
    rw [H.factor,phase_mul H.unit (o.char.unit _),H.phase,zero_add] at he
    exact o.char.sep _ (slope_mem H.slope) _ (mem_insert_self ..) (by rw [char_zero o.char,phase_one,he])
  have ho := H.osc
  rw [e,osc_zero] at ho
  rw [H.factor,e,char_zero o.char,mul_one]
  exact ⟨H.member,ho.symm⟩

theorem undo_point (ha : a∈P) (hx : x∈P) (H : Step P ψ j f w g δ)
    (hh : 0<h) (hi : i≤(codes P).card+2)
    (he : twist ψ f x∈Directions.layer h (twist ψ f a*w^i)) :
    ψ x=ψ a+i*δ ∧ x∈Directions.layer h (a*g^i) := by
  obtain ⟨z,hz,he⟩ := mem_image.mp he
  have hz' := roots_unit hh hz
  have hp : a*g^i*z*f (ψ a+i*δ)=twist ψ f x := by
    rw [←he,H.factor,twist,mul_pow,add_step o.char]
    ring
  have hu : ‖a*g^i*z‖=1 := by simp [o.unit _ ha,H.unit,hz']
  have hq : φ (a*g^i*z)=φ a := by
    have hn : ‖g^i‖=1 := by rw [norm_pow,H.unit,one_pow]
    have hv : ‖a*g^i‖=1 := by rw [norm_mul,o.unit _ ha,hn,one_mul]
    rw [phase_mul hv hz',phase_root hh hz,phase_mul (o.unit _ ha) hn,
      phase_pow H.unit,H.phase,mul_zero,add_zero,add_zero]
  have hr := congrArg φ hp
  rw [phase_mul hu (o.char.unit _),hq,o.phase hx,o.pure _ hx _ ha] at hr
  have eq := o.char.sep _ (progression_mem ha H.slope hi) _ (target_mem hx) (add_left_cancel hr)
  rw [eq,twist] at hp
  exact ⟨eq.symm,mem_image.mpr ⟨_,hz,mul_right_cancel₀ (unit_ne (o.char.unit _)) hp⟩⟩

end Twisting

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
