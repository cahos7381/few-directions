/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipGlobal
/-!
# Bounded catalogues and the high saving threshold
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


/-- Templates of order d can be precomputed without knowing the field or n. -/
def catalogue (d : ℕ) := (roots d).powerset.filter (Template d)

theorem mem_catalogue : A∈catalogue d ↔ Template d A := by
  rw [catalogue,mem_filter,mem_powerset,and_iff_right_iff_imp]
  exact Template.sub

theorem catalogue_bound (hd : 0<d) : (catalogue d).card≤2^d := by
  have := card_filter_le (roots d).powerset (Template d)
  rwa [card_powerset,card_roots hd] at this

theorem Description.bound (o : Description P K s F a g r d k A) (hb : OrderBound K t) :
    s*d≤t := (Nat.mul_le_mul_right d o.large).trans (hb _ o.admissible)

theorem Description.quotient (o : Description P K s F a g r d k A)
    (hb : OrderBound K t) (ht : t<j*s) : d<j := by
  by_contra! hj
  have := (Nat.mul_le_mul_left s hj).trans (o.bound hb)
  rw [mul_comm] at this
  omega

theorem bounded_catalogue (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s,
      OrderBound K t → N≤P.card → 5≤s → (t+2<2*P.card ∨ t+8<4*s) →
      (t+3<P.card ∨ 7≤s) →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
        ∃ d∈Icc 1 (t/s), ∃ A∈catalogue d, ∃ F a g r k, Description P K s F a g r d k A) := by
  obtain ⟨N,hN⟩ := all_fields h
  refine ⟨N,fun K t P s hb hn hs hc ht => ?_⟩
  rw [hN K P s hn hs]
  constructor
  · intro c
    obtain ⟨F,a,g,r,d,k,A,o⟩ := c.reduce hb hc ht
    refine ⟨d,mem_Icc.mpr ⟨o.template.pos,?_⟩,A,mem_catalogue.mpr o.template,F,a,g,r,k,o⟩
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact o.bound hb
  rintro ⟨d,_,A,_,F,a,g,r,k,o⟩
  exact .inl ⟨F,a,g,r,d,k,A,o⟩

theorem singleton_template (hd : 0<d) : Template d {1} := by
  refine ⟨hd,singleton_subset_iff.mpr (one_mem_roots hd),by simp,?_⟩
  intro c _ h
  simpa using h 1 (by simp)

theorem expand_singleton (ha : ‖a‖=1) (hr : 0<r) :
    expand a r {1}=Directions.layer r a := by
  ext z
  rw [expand,mem_lift hr,mem_layer hr (unit_ne ha)]
  simp [stamp]

theorem Description.singleton (o : Description P K s F a g r d k A) (hs : 5≤s) (hd : d≤3) :
    ∃ x, Description P K s F x g r d k {1} := by
  have ho := o.shape hs
  have hh := ho.patch.pos
  have hr := ho.patch.positive
  have hl := Nat.mul_le_mul_left r hd
  obtain ⟨x,hx,he⟩ := ho.patch.small (by omega)
  have hu := layer_unit hh o.anchor hx
  have hf := ((mem_layer hh (unit_ne o.anchor)).mp hx).symm
  have hv := same_layer hh (unit_ne o.anchor) (unit_ne hu) hf
  have hw : stack a g (r*d) k=stack x g (r*d) k := by
    by_cases hk : 2≤k
    · exact same_stack_start (ho.frame hk) hu hf
    rw [show k=1 by have := o.width;omega,stack_single,stack_single,hv]
  refine ⟨x,singleton_template o.template.pos,hu,o.width,o.admissible,o.step,o.infinite,
    o.large,by simpa only [card_singleton,o.template.small hd] using o.balance,?_⟩
  rw [model,expand_singleton hu hr,←he,←hw,←hv]
  exact o.sub

theorem full_stack (ha : ‖a‖=1) (hr : 0<r) (hk : 0<k) :
    model a g r 1 k {1}=stack a g r k := by
  have hs : Directions.layer r a⊆stack a g r k := fun _ hx =>
    mem_stack.mpr ⟨0,hk,by simpa using hx⟩
  rw [model,mul_one,expand_singleton ha hr,sdiff_union_of_subset hs]

theorem front_stack (ha : ‖a‖=1) (hr : 0<r) (d k : ℕ) :
    model a g r d k {1}=(stack a g (r*d) k \ Directions.layer (r*d) a) ∪ Directions.layer r a := by
  rw [model,expand_singleton ha hr]

/-- For savings above a third of the order bound, only one or two r-gons
per full phase are possible. The first phase is a single r-gon in both cases. -/
theorem third (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s,
      OrderBound K t → N≤P.card → 5≤s → t<3*s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
        ∃ F a g r d k, (d=1 ∨ d=2) ∧ Description P K s F a g r d k {1}) := by
  obtain ⟨N,hN⟩ := all_fields h
  refine ⟨max N (10^6),fun K t P s hb hn hs ht => ?_⟩
  rw [hN K P s (by omega) hs]
  constructor
  · intro c
    obtain ⟨F,a,g,r,d,k,A,o⟩ := c.reduce hb (by omega) (by omega)
    have hd := o.quotient hb ht
    have hp := o.template.pos
    obtain ⟨x,hx⟩ := o.singleton hs (by omega)
    exact ⟨F,x,g,r,d,k,by omega,hx⟩
  rintro ⟨F,a,g,r,d,k,_,o⟩
  exact .inl ⟨F,a,g,r,d,k,{1},o⟩

/-- A slightly lower threshold also admits the triple-width tail. -/
theorem quarter (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s,
      OrderBound K t → N≤P.card → 5≤s → t+8<4*s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
        ∃ F a g r d k, d≤3 ∧ Description P K s F a g r d k {1}) := by
  obtain ⟨N,hN⟩ := all_fields h
  refine ⟨max N (10^6),fun K t P s hb hn hs ht => ?_⟩
  rw [hN K P s (by omega) hs]
  constructor
  · intro c
    obtain ⟨F,a,g,r,d,k,A,o⟩ := c.reduce hb (.inr ht) (by omega)
    have hd := o.quotient hb (show t<4*s by omega)
    obtain ⟨x,hx⟩ := o.singleton hs (by omega)
    exact ⟨F,x,g,r,d,k,by omega,hx⟩
  rintro ⟨F,a,g,r,d,k,_,o⟩
  exact .inl ⟨F,a,g,r,d,k,{1},o⟩

end Directions.BandGap.Lift.Drop.Tips
