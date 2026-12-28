module

public import Directions.Conic.JetProbe

/-!
# Testing whether an external point reuses the directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

/-- A chord to q has an old direction and contains no second original point. -/
def accepts (P : Finset ℂ) (q x : ℂ) :=
  code (x-q) ∈ codes P ∧ ∀ y∈P, code (y-q) = code (x-q) → y=x

def hits (P : Finset ℂ) (q : ℂ) := P.filter (accepts P q)

theorem mem_hits : x∈hits P q ↔ x∈P ∧ accepts P q x := mem_filter

theorem code_on (he : x.re≠y.re) : wrap (slope x y)=code (y-x) := by
  rcases lt_or_gt_of_ne he with h|h
  · exact slope_code h
  rw [slope_symm,slope_code h,code_sub_swap]

theorem slope_member (hp : Regular P) (he : q.re≠x.re) :
    slope q x∈slopeSet P ↔ code (x-q)∈codes P := by
  refine ⟨?_,fun h => mem_image_of_mem _ h⟩
  intro h
  obtain ⟨c,hc,hc'⟩ := mem_image.mp h
  obtain ⟨a,ha,b,hb,hne,rfl⟩ := mem_codes.mp hc
  rw [←code_on he,←hc']
  change wrap (slope b a) ∈ codes P
  rw [code_on (hp.re_ne hb ha hne.symm)]
  exact code_sub_mem ha hb hne

theorem acceptance (hp : Regular P) (hx : x∈P) (hq : ∀ y∈P,q.re≠y.re) :
    slope q x∈holes P x ↔ accepts P q x := by
  rw [holes,mem_sdiff,accepts,slope_member hp (hq _ hx)]
  apply and_congr_right
  intro _
  constructor
  · intro hh y hy he
    by_contra hne
    change y≠x at hne
    have ht : slope q y=slope q x := congrArg chart he
    have hg := (collision (hq _ hy)).mpr ht
    have hu := (collision (hq _ hx) (t:=slope q x)).mpr rfl
    have hl := (collision (hp.re_ne hx hy hne.symm)).mp (hu.symm.trans hg)
    exact hh (hl ▸ ray_mem hy hne.symm)
  intro hh hs
  obtain ⟨y,hy,he⟩ := mem_image.mp hs
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have ht := (collision (hp.re_ne hx hy hne.symm)).mpr he
  have hu := (collision (hq _ hx) (t:=slope q x)).mpr rfl
  have hl := (collision (hq _ hy)).mp (hu.trans ht)
  exact hne (hh y hy (by rw [←code_on (hq _ hy),←code_on (hq _ hx),hl]))

theorem hits_inj (P : Finset ℂ) (q : ℂ) : Set.InjOn (fun x => code (x-q)) ↑(hits P q) :=
  fun _ hx _ hy he => (mem_hits.mp hy).2.2 _ (mem_hits.mp hx).1 he

end Jet

end Directions
