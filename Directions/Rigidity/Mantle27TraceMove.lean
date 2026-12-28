module

public import Directions.Rigidity.Mantle27Displace

/-!
# Exact integration of a horizontal second difference
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

def movedTrace (u : Ω → ℝ) (F φ : ℝ → ℝ) (t : ℝ) (p : Ω × ℝ) :=
  (travel u φ t (fun _ => F) p + travel (fun w => -u w) φ t (fun _ => F) p -
    2*(φ p.2*F p.2))/t

theorem FlatTest.single_int (hf : FlatTest φ K) (hi : Integrable F) :
    Integrable (fun x => φ x*F x) :=
  hi.bdd_mul hf.continuous.aestronglyMeasurable (ae_of_all _ hf.bound)

theorem Sweep.trace_int (hs : Sweep ρ u v) (hf : FlatTest φ K)
    (hm : Measurable F) (hi : Integrable F) (t : ℝ) :
    Integrable (movedTrace u F φ t) (ρ.prod volume) :=
  (((hf.travel_fixed hs.first t hm hi).add
    (hf.travel_fixed hs.flip.first t hm hi)).sub'
    (((hf.single_int hi).comp_snd ρ).const_mul 2)).div_const t

omit [MeasurableSpace Ω] in
theorem FlatTest.trace_row (hf : FlatTest φ K) (hi : Integrable F)
    (u : Ω → ℝ) (t : ℝ) (w : Ω) :
    (∫ x, movedTrace u F φ t (w,x)) = horizontal F φ t (u w) := by
  have ht (g : Ω → ℝ) :
      Integrable (fun x => travel g φ t (fun _ => F) (w,x)) :=
    (hi.comp_add_right (t*g w)).bdd_mul hf.continuous.aestronglyMeasurable
      (ae_of_all _ hf.bound)
  have ha := hf.fixed hi (t*u w)
  have hb := hf.fixed hi (t*(-u w))
  have hc := (hf.single_int hi).const_mul 2
  rw [show (fun x => movedTrace u F φ t (w,x)) = (fun x =>
    (travel u φ t (fun _ => F) (w,x) + travel (fun z => -u z) φ t (fun _ => F) (w,x) -
      2*(φ x*F x))/t) from rfl,integral_div,
    integral_sub ((ht u).fun_add (ht (fun z => -u z))) hc,
    integral_add (ht u) (ht (fun z => -u z)),travel_move,travel_move,
    ← integral_add ha hb,← integral_sub (ha.fun_add hb) hc,← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  simp only [secondShift,mul_neg,sub_neg_eq_add]
  ring

theorem Sweep.trace_eval (hs : Sweep ρ u v) (hf : FlatTest φ K)
    (hm : Measurable F) (hi : Integrable F) (t : ℝ) :
    (∫ p, movedTrace u F φ t p ∂ρ.prod volume) =
      ∫ w, Mantle.horizontal F φ t (u w) ∂ρ := by
  rw [integral_prod _ (hs.trace_int hf hm hi t)]
  exact integral_congr_ae (ae_of_all _ (hf.trace_row hi u t))

end Directions.Mantle
