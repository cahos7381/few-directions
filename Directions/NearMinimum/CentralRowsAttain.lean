module

public import Directions.NearMinimum.CentralRowsRotate

/-!
# Exactly Dn distinct rows with Dn distinct records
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

namespace OrbitTable
open ManyRim RimRows

theorem palette_count (hn : 0<n) (U : Finset ℂ) (v : ℂ) :
    (ManyRim.palette U n v).card = U.card*n := by
  have hi : Set.InjOn (fun e : ℂ × ℂ => bundle e.1 v e.2) ↑(U ×ˢ poly n) := by
    rintro ⟨u,a⟩ ha ⟨w,b⟩ hb he
    simp only [bundle,Prod.mk.injEq,neg_inj] at he
    obtain ⟨rfl,h₁,_⟩ := he
    have hz : a ≠ 0 := unit_ne (roots_unit hn (mem_product.mp ha).2)
    rw [mul_right_cancel₀ hz h₁]
  rw [ManyRim.palette,card_image_of_injOn hi,card_product,card_roots hn]

theorem attain (hn : 7≤n) (hd : D+2≤n) :
    ∃ I T, Config (poly n) I T ∧ I.card=D*n ∧ (data (poly n) I T).card=D*n := by
  have hp : 0<n := by omega
  obtain ⟨v,U,hc,hv,hu,ht⟩ := choose hd
  obtain ⟨g,hg,he⟩ := enumerate (U ×ˢ poly n)
  let I := range (U ×ˢ poly n).card
  let T := fun i => row v (g i)
  have hs (i) (hi : i ∈ I) : g i ∈ U ×ˢ poly n := he ▸ mem_image_of_mem _ hi
  have ha (i) (hi : i ∈ I) : (T i).Proper (poly n) := ht _ (hs i hi)
  have h₁ : Standard (fun z => ‖z‖=1) := Or.inl rfl
  refine ⟨I,T,⟨h₁.general (fun _ hx => roots_unit hp hx),ha,?_⟩,?_,?_⟩
  · intro i hi j hj h
    exact hg hi hj (row_inj (unit_ne (roots_unit hp (mem_product.mp (hs i hi)).2)) h)
  · unfold I
    rw [card_range,card_product,hc,card_roots hp]
  rw [size,←hc,←palette_count hp U v]
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro w hw
    obtain ⟨⟨i,p⟩,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hm,hn⟩ := at_row.mp hi
    obtain ⟨h₂,h₃⟩ := mem_product.mp (hs i hi)
    exact mem_image.mpr ⟨((g i).1,(g i).2*p),mem_product.mpr ⟨h₂,mul_mem_roots hp h₃ hm⟩,
      (read_product hp (ha i hi) hm hn (u:=(g i).1) (v:=v) rfl rfl).symm⟩
  intro w hw
  obtain ⟨⟨u,x⟩,he',rfl⟩ := mem_image.mp hw
  obtain ⟨h₂,h₃⟩ := mem_product.mp he'
  obtain ⟨a,ha',p,hp',hne,hw⟩ := fill hn (hu h₂) hv h₃
  obtain ⟨i,hi,hg'⟩ := mem_image.mp (show (u,a) ∈ I.image g by
    unfold I
    rw [he]
    exact mem_product.mpr ⟨h₂,ha'⟩)
  have ht' : T i = row v (u,a) := congrArg (row v) hg'
  change bundle u v x ∈ _
  have hh := read_product hp (ht (u,a) (mem_product.mpr ⟨h₂,ha'⟩)) hp' hne
    (u:=u) (v:=v) rfl rfl
  change ink (row v (u,a)) p = bundle u v (a*p) at hh
  change a*p=x at hw
  rw [←hw,←hh,←ht']
  exact in_colors hi hp' (by rwa [ht'])

end OrbitTable

end CompleteViews

end Directions
