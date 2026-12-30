/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticMiddle

/-!
# Three complete layers with six distinct product layers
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



theorem powers_mul (X Y : Finset ℂ) (h : ℕ) :
    powers (X*Y) h=powers X h * powers Y h := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    rw [mul_pow]
    exact mul_mem_mul (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  intro hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_,mul_mem_mul hx hy,mul_pow ..⟩

theorem thick_products (hu : UnitSet X) (hh : 0<h)
    (hd : ∀ x∈X,h+2<2*(tip X x h).card) :
    (products X).card=(powers X h*powers X h).card*h := by
  have he : products X=fill (X*X) h := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products hu).mp hz
      exact fill_sub hh _ (mul_mem_mul ha hb)
    intro z hz
    obtain ⟨p,hp,he⟩ := (in_fill hh).mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
    obtain ⟨S,hS,hc,hs⟩ := block hu hh ha hb (hd _ ha) (hd _ hb)
    have hn := mul_ne_zero (unit_ne (hu _ ha)) (unit_ne (hu _ hb))
    have eq : S=Directions.layer h (a*b) := eq_of_subset_of_card_le
      (fun _ hx => (mem_layer hh hn).mpr (hs _ hx)) (by rw [card_layer hh hn,hc])
    exact hS (by rw [eq,mem_layer hh hn];exact he.symm)
  rw [he,fill_card (unit_mul hu hu) hh,←powers_mul]
  rfl

def Triple (P : Finset ℂ) (h : ℕ) : Prop :=
  UnitSet P ∧ 3≤h ∧ P.card=3*h ∧ (powers P h).card=3 ∧ (powers P h*powers P h).card=6

theorem full_tips (hu : UnitSet P) (hh : 0<h)
    (hc : (powers P h).card*h=P.card) (hx : x∈P) : (tip P x h).card=h := by
  have he : P=fill P h := eq_of_subset_of_card_le (fill_sub hh _)
    (by rw [fill_card hu hh];exact hc.le)
  have hs := orbit_sub hu hh hx
  rw [←he] at hs
  rw [tip,inter_eq_right.mpr hs,card_layer hh (unit_ne (hu _ hx))]

theorem triple_of (hu : UnitSet P) (hh : 3≤h) (hc : (powers P h).card≤3)
    (hn : P.card=3*h) (hm : (codes P).card=6*h) : Triple P h := by
  have hh' : 0<h := by omega
  have ht : (powers P h).card=3 := by
    have hl := card_le_card (fill_sub hh' P)
    rw [fill_card hu hh',hn] at hl
    exact le_antisymm hc (Nat.le_of_mul_le_mul_right hl hh')
  have hp := thick_products hu hh' (fun _ hx => by
    rw [full_tips hu hh' (by rw [ht,hn]) hx];omega)
  rw [prod_card,hm] at hp
  exact ⟨hu,hh,hn,ht,mul_right_cancel₀ hh'.ne' hp.symm⟩

theorem Triple.count (o : Triple P h) : (codes P).card=2*P.card := by
  obtain ⟨hu,hh,hn,hc,hs⟩ := o
  have hh' : 0<h := by omega
  have ht := thick_products hu hh' (fun _ hx => by
    rw [full_tips hu hh' (by rw [hc,hn]) hx];omega)
  rw [←prod_card,ht,hs,hn]
  omega

theorem three_labels (hu : UnitSet X) (ht : NoTwins X h) (ho : ¬InOrbit X h) :
    3≤(powers X h*powers X h).card := by
  unfold InOrbit at ho
  push Not at ho
  obtain ⟨x,hx,y,hy,hne⟩ := ho
  have ha : x^h∈powers X h := mem_image_of_mem _ hx
  have hb : y^h∈powers X h := mem_image_of_mem _ hy
  have h₁ := pow_ne_zero h (unit_ne (hu _ hx))
  have h₂ := pow_ne_zero h (unit_ne (hu _ hy))
  have hx' : x^h*x^h≠x^h*y^h := fun he => hne (mul_left_cancel₀ h₁ he)
  have hy' : x^h*y^h≠y^h*y^h := fun he => hne (mul_right_cancel₀ h₂ he)
  have hz' : x^h*x^h≠y^h*y^h := by rw [←pow_two,←pow_two];exact ht _ hx _ hy hne
  have hs : {x^h*x^h,x^h*y^h,y^h*y^h}⊆powers X h*powers X h := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mul_mem_mul ha ha,mul_mem_mul ha hb,mul_mem_mul hb hb⟩
  have := card_le_card hs
  simpa [hx',hy',hz'] using this

end Directions.BandGap.Lift.Drop.Gram.Window
