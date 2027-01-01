/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.CGRealMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Ordinary Cartesian slopes. Vertical is the exceptional value,
so the complex chart of a real direction is the negative reciprocal. -/

namespace Cartesian

def slope (p z : ℝ × ℝ) : Option ℝ :=
  if z.1=p.1 then none else some ((z.2-p.2)/(z.1-p.1))

def slopes (P : Finset (ℝ × ℝ)) :=
  P.offDiag.image fun r => slope r.1 r.2

def baseline (A : Finset ℝ) := A.image fun x => (x,(0:ℝ))

def scene (A : Finset ℝ) (T : Finset (ℝ × ℝ)) := baseline A ∪ T

def excess (A : Finset ℝ) (T : Finset (ℝ × ℝ)) :=
  (slopes (scene A T)).card-A.card-1

def triangle (q : ℝ) : Finset (ℝ × ℝ) := {(0,1),(-1,1),(0,q⁻¹)}

def dual : Option ℝ → Option ℝ
  | none => some 0
  | some r => if r=0 then none else some (-r⁻¹)

theorem involution : Function.Involutive dual := by
  rintro (_|r)
  · simp [dual]
  by_cases h : r=0
  · simp [dual,h]
  simp [dual,h]

def label (r : Option ℝ) : Option ℂ := Option.map Complex.ofReal (dual r)

theorem label_injective : Function.Injective label :=
  (Option.map_injective Complex.ofReal_injective).comp involution.injective

theorem slope_lift {p z : ℝ × ℝ} (hne : p≠z) :
    ComplexGap.slope (liftPoint p) (liftPoint z)=label (slope p z) := by
  by_cases hx : z.1=p.1
  · have hy : p.2≠z.2 := fun he => hne (Prod.ext hx.symm he)
    simp [ComplexGap.slope,liftPoint,slope,label,dual,hx,hy]
  by_cases hy : p.2=z.2
  · simp [ComplexGap.slope,liftPoint,slope,label,dual,hx,hy]
  have h : (z.2-p.2)/(z.1-p.1)≠0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) (sub_ne_zero.mpr hx)
  simp only [ComplexGap.slope,liftPoint,slope,label,Complex.ofReal_inj,ite_eq_right hx,
    ite_eq_right hy,dual,ite_eq_right h,Option.map_some,Option.some.injEq]
  rw [inv_div,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sub,
    ←neg_sub (z.2:ℂ) (p.2:ℂ),div_neg_eq_neg_div]

theorem offDiag_map {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (P : Finset α) {f : α → β} (hf : Function.Injective f)
    (g : γ → δ) (u : α → α → γ) (v : β → β → δ)
    (h : ∀ a b, a≠b → v (f a) (f b)=g (u a b)) :
    ((P.image f).offDiag.image fun r => v r.1 r.2)=
      (P.offDiag.image fun r => u r.1 r.2).image g := by
  ext d
  constructor
  · intro hd
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hp
    change a∈P.image f at ha
    change b∈P.image f at hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have he : x≠y := fun he => hn (congrArg f he)
    exact mem_image.mpr ⟨u x y,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,rfl⟩,
      (h _ _ he).symm⟩
  intro hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  exact mem_image.mpr ⟨(f x,f y),mem_offDiag.mpr
    ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun he => hn (hf he)⟩,h _ _ hn⟩

theorem directions_eq (P : Finset (ℝ × ℝ)) :
    directions (liftTemplate P)=(slopes P).image label :=
  offDiag_map P liftPoint_injective label slope ComplexGap.slope (fun _ _ h => slope_lift h)

theorem slopes_card (P : Finset (ℝ × ℝ)) :
    (directions (liftTemplate P)).card=(slopes P).card := by
  rw [directions_eq,card_image_of_injective _ label_injective]

theorem scene_eq (A : Finset ℝ) (T : Finset (ℝ × ℝ)) :
    liftTemplate (scene A T) =
      ComplexGap.scene (A.image Complex.ofReal) (liftTemplate T) := by
  rw [scene,liftTemplate,image_union,baseline,image_image,ComplexGap.scene,
    ComplexGap.baseline,image_image]
  simp [liftPoint,liftTemplate,Function.comp_def]

theorem excess_eq (A : Finset ℝ) (T : Finset (ℝ × ℝ)) :
    excess A T=ComplexGap.excess (A.image Complex.ofReal) (liftTemplate T) := by
  rw [excess,ComplexGap.excess,←scene_eq,slopes_card,
    card_image_of_injective _ Complex.ofReal_injective]

theorem triangle_eq (q : ℝ) : liftTemplate (triangle q)=ComplexGap.triangle (q:ℂ) := by
  simp [liftTemplate,liftPoint,triangle,ComplexGap.triangle,apex]

end Cartesian

end Directions.Critical.ComplexGap.RealModel
