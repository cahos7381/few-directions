module

public import Directions.NearMinimum.CentralRowsClosed

/-!
# Row classes on a single standard conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}

def profile (c : Duo.Parameters P G) (a : Tri) :=
  (c.point a.b / c.point a.a,c.point a.c / c.point a.a)

def signature (c : Duo.Parameters P G) (w : Color) :=
  (c.dir w.2.1 / c.dir w.1,c.dir w.2.2 / c.dir w.1)

def labels (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) :=
  I.image (fun i => profile c (T i))

def flock (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) (a : G × G) :=
  I.filter (fun i => profile c (T i)=a)

def bucket (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) (a : G × G) :=
  (colors P I T).filter (fun w => signature c w=a)

theorem reading (c : Duo.Parameters P G) (ha : a.Proper P) (hp : p ∈ P) (hn : p ∉ a.pts) :
    signature c (ink a p)=profile c a := by
  obtain ⟨hx,hy,hz,_⟩ := ha
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  simp only [signature,ink,profile,fan,c.prod _ hx _ hp h₁.symm,c.prod _ hy _ hp h₂.symm,
    c.prod _ hz _ hp h₃.symm,mul_div_mul_right_eq_div]

theorem row_sum (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) :
    I.card=∑ e ∈ labels c I T, (flock c I T e).card :=
  card_eq_sum_card_fiberwise (f:=fun i => profile c (T i)) (fun _ hi => mem_image_of_mem _ hi)

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem color_sum :
    (colors P I T).card=∑ e ∈ labels c I T, (bucket c I T e).card := by
  apply card_eq_sum_card_fiberwise (f:=signature c)
  intro w hw
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hp,hn⟩ := at_row.mp he
  exact mem_image.mpr ⟨_,hi,(reading c (cfg.proper _ hi) hp hn).symm⟩

theorem first_inj (e₀ : G × G) :
    Set.InjOn (fun i => c.point (T i).a) ↑(flock c I T e₀) := by
  intro i hi j hj he
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  have ht := h₁.trans h₂.symm
  change c.point (T i).a = c.point (T j).a at he
  simp only [profile,Prod.mk.injEq,he,div_left_inj] at ht
  obtain ⟨ha,hb,hc,_⟩ := cfg.proper _ hi
  obtain ⟨ha',hb',hc',_⟩ := cfg.proper _ hj
  apply cfg.unique hi hj
  have h₁ := c.inj ha ha' he
  have h₂ := c.inj hb hb' ht.1
  have h₃ := c.inj hc hc' ht.2
  have ha : ∀ x y : Tri, x.a=y.a → x.b=y.b → x.c=y.c → x=y := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩
    simp
    grind
  exact ha _ _ h₁ h₂ h₃

theorem flock_le (e₀ : G × G) :
    (flock c I T e₀).card ≤ P.card := by
  rw [←card_image_of_injOn (first_inj cfg c e₀)]
  exact (card_le_card (image_subset_iff.mpr (fun i hi =>
    mem_image_of_mem c.point (cfg.proper i (mem_filter.mp hi).1).1))).trans card_image_le


end Board

end CompleteViews

end Directions
