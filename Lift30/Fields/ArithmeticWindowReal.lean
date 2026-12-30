/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowField
public import Lift30.Pencils.OuterReal

/-!
# Separation of real parameters, product ratios and candidate progressions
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


theorem thin_bound (ht : Thin P 2) : FibreBound P 2 := by
  intro v
  by_cases hn : (cell P v).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx',rfl⟩ := mem_cell.mp hx
    exact ht.cap hx'
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

def expanded (P : Finset ℂ) (S T₀ : Finset ℝ) (term : ℝ → ℝ → ℕ → ℝ) :=
  S ∪ ((params P ×ˢ T₀) ×ˢ range ((codes P).card+3)).image
    (fun r => term r.1.1 r.1.2 r.2)

theorem expanded_mem {term : ℝ → ℝ → ℕ → ℝ} (hx : x∈P) (hd : δ∈T₀)
    (hi : i≤(codes P).card+2) : term x.re δ i∈expanded P S T₀ term :=
  mem_union_right _ (mem_image.mpr ⟨((x.re,δ),i),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,hd⟩,mem_range.mpr (by omega)⟩,rfl⟩)

theorem extend_add (o : AddChar (S ∪ T₀) f) : AddChar S f :=
  ⟨o.unit,o.add,fun _ hx _ hy => o.sep _ (mem_union_left _ hx) _ (mem_union_left _ hy)⟩

theorem extend_mul (o : MulChar (S ∪ T₀) f) : MulChar S f :=
  ⟨o.unit,o.mul,o.neg,fun _ hx _ hy => o.sep _ (mem_union_left _ hx) _ (mem_union_left _ hy)⟩

def sums (P : Finset ℂ) := params P∪(params P+params P)
def deltas (P : Finset ℂ) := params P+params P-(params P+params P)
def pairs (P : Finset ℂ) := params P∪params P*params P
def ratios (P : Finset ℂ) := (params P*params P)/(params P*params P)

theorem char_zero (o : AddChar S f) : f 0=1 :=
  mul_left_cancel₀ (unit_ne (o.unit 0)) (by rw [←o.add,zero_add,mul_one])

theorem add_step (o : AddChar S f) (α δ : ℝ) (i : ℕ) :
    f (α+i*δ)=f α*f δ^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,o.add,ih,pow_succ,mul_assoc]

theorem char_one (o : MulChar S f) : f 1=1 :=
  mul_left_cancel₀ (unit_ne (o.unit 1)) (by rw [←o.mul _ _ one_ne_zero one_ne_zero,one_mul,mul_one])

theorem mul_step (o : MulChar S f) (ha : α≠0) (hb : β≠0) (i : ℕ) :
    f (α*β^i)=f α*f β^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,←mul_assoc,o.mul _ _ (mul_ne_zero ha (pow_ne_zero _ hb)) hb,
      ih,pow_succ,mul_assoc]

theorem pool_four (hw : w∈pool (picture P f)) :
    ∃ x∈P, ∃ y∈P, ∃ z∈P, ∃ v∈P, f x.re*f y.re / (f z.re*f v.re)=w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ha
  obtain ⟨z,hz,v,hv,rfl⟩ := mem_mul.mp hb
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  exact ⟨_,hx',_,hy',_,hz',_,hv',rfl⟩

theorem add_lift (o : AddChar S f) (hw : w∈pool (picture P f)) :
    ∃ δ∈deltas P, f δ=w := by
  obtain ⟨x,hx,y,hy,z,hz,v,hv,rfl⟩ := pool_four hw
  refine ⟨_,mem_sub.mpr ⟨_,add_mem_add (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    _,add_mem_add (mem_image_of_mem _ hz) (mem_image_of_mem _ hv),rfl⟩,?_⟩
  rw [←o.add,←o.add,eq_div_iff (unit_ne (o.unit _)),←o.add,sub_add_cancel]

theorem mul_lift (o : MulChar S f) (hp : ∀ x∈P,Hyp x) (hw : w∈pool (picture P f)) :
    ∃ β∈ratios P, β≠0 ∧ f β=w := by
  obtain ⟨x,hx,y,hy,z,hz,v,hv,rfl⟩ := pool_four hw
  have h₁ := (hp _ hx).re_ne_zero
  have h₂ := (hp _ hy).re_ne_zero
  have h₃ := (hp _ hz).re_ne_zero
  have h₄ := (hp _ hv).re_ne_zero
  have hn := mul_ne_zero h₃ h₄
  have ht := div_ne_zero (mul_ne_zero h₁ h₂) hn
  refine ⟨_,mem_div.mpr ⟨_,mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    _,mul_mem_mul (mem_image_of_mem _ hz) (mem_image_of_mem _ hv),rfl⟩,ht,?_⟩
  rw [←o.mul _ _ h₁ h₂,←o.mul _ _ h₃ h₄,eq_div_iff (unit_ne (o.unit _)),
    ←o.mul _ _ ht hn,div_mul_cancel₀ _ hn]

end Directions.BandGap.Lift.Drop.Gram.Window
