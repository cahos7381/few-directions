/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdOpen
/-!
# Orienting a single run or a double run with one missing point
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ}
local notation "φ" => Corona.phase


variable {d₀ : Bool}

def copies (d₀ : Bool) (k : ℕ) := if d₀ then 2*k-1 else k

structure Spine (P : Finset ℂ) (a g : ℂ) (k : ℕ) (d₀ : Bool) : Prop where
  anchor : ‖a‖=1
  step : ‖g‖=1
  free : Aperiodic g
  length : 4≤k
  size : P.card=copies d₀ k
  mem : ∀ z, z∈P ↔ ∃ i<k, z=a*g^i ∨ (d₀=true ∧ 0 < i ∧ z= -(a*g^i))

theorem reverse_power (hg : g≠0) (hi : i≤k) : a*g^k*g⁻¹^i=a*g^(k-i) := by
  have ht : g^k=g^(k-i)*g^i := by rw [←pow_add,Nat.sub_add_cancel hi]
  rw [ht,inv_pow,mul_assoc a,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hg),mul_one]

namespace Border
variable (o : Border P a g h k)
include o

theorem reverse : Border P (a*g^(k+1)) g⁻¹ h k := by
  have hg := unit_ne o.frame.step
  have hv : ‖g⁻¹‖=1 := by rw [norm_inv,o.frame.step,inv_one]
  have hh := o.frame.infinite
  have hf : Aperiodic g⁻¹ := by
    rw [aperiodic_iff hv,←one_div,phase_div norm_one o.frame.step,phase_one,zero_sub,neg_ne_zero]
    exact (aperiodic_iff o.frame.step).mp hh
  refine ⟨⟨o.frame.coord_unit _,hv,hf,o.frame.pos,by omega⟩,o.length,?_,o.last,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,he⟩ := mem_stack.mp (o.sub hz)
    exact mem_stack.mpr ⟨k+1-i,by omega,by rwa [reverse_power hg (by omega),Nat.sub_sub_self
      (by omega : i≤k+1)]⟩
  · rw [reverse_power hg le_rfl,Nat.sub_self,pow_zero,mul_one]
    exact o.first
  intro i hi hj
  rw [reverse_power hg hj.le]
  exact o.full _ (by omega) (by omega)

theorem align (ho : h=1 ∨ (h=2 ∧ (tip P a h).card+(tip P (a*g^(k+1)) h).card=3)) :
    ∃ b w, Border P b w h k ∧ (tip P b h).card=1 ∧ (tip P (b*w^(k+1)) h).card=h := by
  have h₁ := card_pos.mpr o.first
  have h₂ := card_pos.mpr o.last
  have h₃ := (from_tip o.frame.anchor o.frame.pos o.first).bound
  have h₄ := (from_tip (o.frame.coord_unit _) o.frame.pos o.last).bound
  by_cases he : (tip P a h).card=1
  · exact ⟨_,_,o,he,by omega⟩
  refine ⟨_,_,o.reverse,by omega,?_⟩
  rw [reverse_power (unit_ne o.frame.step) le_rfl,Nat.sub_self,pow_zero,mul_one]
  omega

theorem tall (hn : (tip P (a*g^(k+1)) h).card=h) (hi : 0 < i) (hj : i<k+2) :
    Directions.layer h (a*g^i)⊆P := by
  by_cases he : i=k+1
  · rw [he]
    exact (eq_of_subset_of_card_le
      (show tip P (a*g^(k+1)) h ⊆ Directions.layer h (a*g^(k+1)) from inter_subset_right)
      (by rw [hn,card_layer o.frame.pos (unit_ne (o.frame.coord_unit _))])) ▸
        (show tip P (a*g^(k+1)) h⊆P from inter_subset_left)
  exact o.full _ hi (by omega)

theorem spine (hd : h=1 ∨ h=2) (hl : (tip P a h).card=1)
    (hr : (tip P (a*g^(k+1)) h).card=h) : ∃ b d₀, Spine P b g (k+2) d₀ := by
  obtain ⟨b,hb⟩ := card_eq_one.mp hl
  have ht : b∈tip P a h := by rw [hb];simp
  obtain ⟨hp,hq⟩ := mem_inter.mp ht
  have hv := o.unit _ hp
  have he := (mem_layer o.frame.pos (unit_ne o.frame.anchor)).mp hq
  have hh : ∀ i, (b*g^i)^h=(a*g^i)^h := fun i => by rw [mul_pow,mul_pow,he]
  refine ⟨b,decide (h=2),hv,o.frame.step,o.frame.infinite,by have := o.length;omega,?_,?_⟩
  · rw [o.population,hl,hr,copies]
    rcases hd with rfl|rfl <;> simp
    omega
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,hz'⟩ := mem_stack.mp (o.sub hz)
    refine ⟨i,hi,?_⟩
    by_cases h₀ : i=0
    · have hm : z∈tip P a h := mem_inter.mpr ⟨hz,by simpa [h₀] using hz'⟩
      rw [hb,mem_singleton] at hm
      exact .inl (by simp [hm,h₀])
    have hw : z^h=(b*g^i)^h := ((mem_layer o.frame.pos
      (unit_ne (o.frame.coord_unit _))).mp hz').trans (hh i).symm
    rcases hd with rfl|rfl
    · exact .inl (by simpa using hw)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with e|e
    · exact .inl e
    exact .inr ⟨by decide,by omega,e⟩
  rintro ⟨i,hi,rfl|⟨h₂,h₀,rfl⟩⟩
  · by_cases h₀ : i=0
    · simpa [h₀] using hp
    exact o.tall hr (by omega) hi ((mem_layer o.frame.pos (unit_ne (o.frame.coord_unit _))).mpr
      (hh i))
  apply o.tall hr h₀ hi
  rw [mem_layer o.frame.pos (unit_ne (o.frame.coord_unit _)),(of_decide_eq_true h₂ : h=2),neg_sq]
  simpa [show h=2 from of_decide_eq_true h₂] using hh i

end Border

theorem spine_of_picture (t : Thin (picture P f) 2) (hn : 25≤P.card) (ho : Odd P.card)
    (hm : (codes P).card+3=2*P.card) (hp : (picture P f).card=P.card)
    (hc : (products (picture P f)).card≤(codes P).card) :
    ∃ a g k d₀, Spine (picture P f) a g k d₀ := by
  obtain ⟨_,_,_,_,o,hh⟩ := from_picture t hn ho hm hp hc
  obtain ⟨_,_,o',hl,hr⟩ := o.align hh
  obtain ⟨b,d₀,hb⟩ := o'.spine (by omega) hl hr
  exact ⟨_,_,_,_,hb⟩

theorem Spine.select (o : Spine (picture P f) a g k d₀) :
    ∃ v : ℕ → ℂ, ∀ i<k, v i∈P ∧ f (v i).re=a*g^i := by
  have h : ∀ i : ℕ, ∃ z : ℂ, i<k → z∈P ∧ f z.re=a*g^i := by
    intro i
    by_cases hi : i<k
    · obtain ⟨z,hz,ht⟩ := mem_image.mp ((o.mem _).mpr ⟨i,hi,.inl rfl⟩)
      exact ⟨z,fun _ => ⟨hz,ht⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice h

end Directions.BandGap.Lift.Drop.Gram.Three
