/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveChoices

/-!
# A normalized column, its conjugate projectivity and the two quartics
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {U : Finset ℂ} {m : ℕ} {e f s t x y : ℂ} {F G : Form} {σ : ℂ ≃+* ℂ}

def shade (σ : ℂ ≃+* ℂ) (F : Form) : Form := ⟨σ F.a,σ F.b,σ F.c,σ F.d⟩
def Shift (m : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x : ℂ,x^m=1 → σ x=x^2

theorem shade_proper (σ : ℂ ≃+* ℂ) (hf : F.Proper) : (shade σ F).Proper := by
  show σ F.a*σ F.d≠σ F.b*σ F.c
  rw [←map_mul,←map_mul]
  exact fun h => hf (σ.injective h)

theorem shade_holds (σ : ℂ ≃+* ℂ) (he : F.Holds x y) : (shade σ F).Holds (σ x) (σ y) := by
  unfold Form.Holds at he
  simpa only [shade,Form.Holds,map_add,map_mul] using congrArg σ he

theorem doubled_root (hx : x^m=1) : x^(2*m)=1 := by
  rw [mul_comm,pow_mul,hx,one_pow]

theorem quartic_iff (hf : F.Proper) (he : F.Holds x y) :
    (quartic F G).eval x=0 ↔ G.Holds (x^2) (y^2) := by
  refine ⟨?_,fun h => quartic_root he h⟩
  intro h
  simp only [quartic,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow] at h
  have hn := pow_ne_zero 2 (hf.den he)
  unfold Form.Holds at he ⊢
  rw [←he,mul_pow,sub_eq_zero,mul_left_comm (G.a*x^2+G.b)] at h
  exact ((mul_right_inj' hn).mp h).symm

structure Column (m : ℕ) (F : Form) (U : Finset ℂ) (e f : ℂ) : Prop where
  odd : Odd m
  card : U.card=4
  roots : ∀ x∈U,x^m=1
  left : e^m=1
  right : f^m=1
  distinct : e≠f
  prod : (∏ x∈U,x)=e*f
  proper : F.Proper
  mixed : F.Mixed
  graph : ∀ x∈U,∃ y,y^m=1 ∧ F.Holds x y
  extra : ∀ x, x=e ∨ x=f → ∃ y,y^m=1 ∧ F.Holds (-x) y
  alone : ∀ x∈dom F (2*m),¬F.Holds (-x) (-value F x)

namespace Column
variable (d : Column m F U e f)
include d

theorem pos : 0<m := positive d.odd
theorem large : 2<U.card := by rw [d.card];decide
theorem power (x) (hx : x∈U) : (value F x)^m=1 := by
  obtain ⟨_,hy,he⟩ := d.graph _ hx
  rwa [value_eq d.proper he]

theorem holds (x) (hx : x∈U) : F.Holds x (value F x) := by
  obtain ⟨_,_,he⟩ := d.graph _ hx
  rwa [value_eq d.proper he]

theorem neg_power (h : x=e ∨ x=f) : x^m=1 := by
  rcases h with rfl|rfl
  · exact d.left
  exact d.right

theorem sample : Sample U id (value F) (2*m) F := by
  have hh : 0<2*m := Nat.mul_pos (by decide) d.pos
  refine ⟨Function.injective_id.injOn,?_,fun _ h => (mem_roots hh).mpr (doubled_root (d.roots _ h)),
    fun _ h => (mem_roots hh).mpr (doubled_root (d.power _ h)),d.proper,d.mixed,d.holds⟩
  intro x hx y hy e
  exact d.proper.inject (d.holds _ hx) (by rw [e];exact d.holds _ hy)

theorem chart (hs : Shift m σ) : Chart U id (value F) m F (shade σ F) := by
  refine ⟨d.sample,d.odd,shade_proper σ d.proper,fun x hx => ?_⟩
  have h := shade_holds σ (d.holds _ hx)
  rw [hs _ (d.roots _ hx),hs _ (d.power _ hx)] at h
  rwa [id_eq,pow_add,pow_add,d.roots _ hx,d.power _ hx,one_mul,one_mul]

theorem defined (hx : ‖x‖=1) : F.Holds x (value F x) :=
  d.sample.defined (Nat.mul_pos (by decide) d.pos) d.large hx

theorem no_anti (hx : x^(2*m)=1) (hy : y^(2*m)=1) (he : F.Holds x y)
    (hf : F.Holds (-x) (-y)) : False := by
  have h : 0<2*m := Nat.mul_pos (by decide) d.pos
  exact d.alone x (mem_filter.mpr ⟨(mem_roots h).mpr hx,y,(mem_roots h).mpr hy,he⟩)
    (by rwa [value_eq d.proper he])

theorem shifted (hs : Shift m σ) (x) (hx : x∈U) :
    ((shade σ F).scale 1 1).Holds (x^2) ((value F x)^2) := by
  rw [Form.scale_iff,one_mul,one_mul,←hs _ (d.roots _ hx),←hs _ (d.power _ hx)]
  exact shade_holds σ (d.holds _ hx)

theorem negative (hs : Shift m σ) (h : x=e ∨ x=f) :
    (quartic F ((shade σ F).scale (-1) 1)).eval (-x)=0 := by
  obtain ⟨y,hy,he⟩ := d.extra _ h
  apply quartic_root he
  rw [Form.scale_iff,neg_one_mul,neg_sq,one_mul,←hs _ (d.neg_power h),←hs _ hy,←map_neg]
  exact shade_holds σ he

theorem neg_not (hs : Shift m σ) (h : x∈bundle U e f) :
    (quartic F ((shade σ F).scale (-1) 1)).eval x≠0 := by
  intro q
  have hx : x^m=1 := by
    rcases bundle_mem.mp h with h|h
    · exact d.roots _ h
    exact d.neg_power h
  have hu := root_unit d.pos hx
  have hn := unit_ne hu
  have he := d.defined hu
  have hv := (quartic_iff d.proper he).mp q
  rw [Form.scale_iff,neg_one_mul,one_mul] at hv
  rcases bundle_mem.mp h with h|h
  · have hw := d.shifted hs x h
    rw [Form.scale_iff,one_mul,one_mul] at hw
    exact pow_ne_zero 2 hn (neg_eq_self.mp ((shade_proper σ d.proper).inject hv hw))
  obtain ⟨y,hy,hf⟩ := d.extra _ h
  have hw := shade_holds σ hf
  rw [map_neg,hs _ hx,hs _ hy] at hw
  have hh := (shade_proper σ d.proper).unique hv hw
  have hy' := doubled_root hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ht|ht
  · have h' : F.Holds x y := by rwa [←ht]
    exact hn (neg_eq_self.mp (d.proper.inject hf h'))
  exact d.no_anti (x:=-x) (by rw [pow_mul,neg_sq,←pow_mul,doubled_root hx]) hy' hf
    (by rw [neg_neg,←ht];exact he)

end Column
end Panel
end Fu

end Directions.BandGap.Lift
