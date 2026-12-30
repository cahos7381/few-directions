module

public import Addenda.Asymptotics.SlopeSum29Secant

/-!
# Many hits with both coordinates in the actual slope set

If the product constant vanished, at most one target could lie on each
coordinate line. Three targets suffice to exclude that case.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

variable {P W : Finset ℂ} {p : ℂ} {x y : ℂ} {s : ℕ}

theorem ray_inj (hp : Wiring.Regular P) (ha : p ∈ P)
    (hw : W ⊆ P) (hn : p ∉ W) :
    Set.InjOn (slope p) ↑W := by
  intro a hx b hy hh
  exact hp.unique (i:=tick P p a)
    ⟨ha,hw hx,fun h => hn (h ▸ hx),rfl⟩
    ⟨ha,hw hy,fun h => hn (h ▸ hy),congrArg (rank (slopeSet P)) hh.symm⟩

theorem nonzero {f g : ℂ → ℝ} {a b k : ℝ} (hs : 3 ≤ W.card)
    (hf : Set.InjOn f ↑W) (hg : Set.InjOn g ↑W)
    (hh : ∀ z ∈ W, (f z-a)*(g z-b)=k) : k ≠ 0 := by
  rintro rfl
  let A := W.filter fun z => f z = a
  let B := W.filter fun z => g z = b
  have ha : A.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    hf (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hb : B.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    hg (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hw : W ⊆ A ∪ B := by
    intro z hz
    rcases mul_eq_zero.mp (hh z hz) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,sub_eq_zero.mp h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,sub_eq_zero.mp h⟩)
  have := (card_le_card hw).trans (card_union_le ..)
  omega

theorem ellipse_hits (hp : Wiring.Regular P) (hw : W ⊆ P) (he : OnEllipse W)
    (hn : 5 ≤ W.card) :
    ∃ (k : ℝ) (p : Pt), k ≠ 0 ∧ Hits (branch k p) (slopeSet P) (slopeSet P) (W.card-2) := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < W.card by omega)
  have hxy := hp.re_ne (hw hx) (hw hy) hne
  let A := (W.erase x).erase y
  have hA : A ⊆ P := (erase_subset ..).trans ((erase_subset ..).trans hw)
  have h₁ : x ∉ A := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have h₂ : y ∉ A := notMem_erase _ _
  have h₃ : A.card = W.card-2 := by
    have := card_erase_add_one (show y ∈ W.erase x from mem_erase.mpr ⟨hne.symm,hy⟩)
    have := card_erase_add_one hx
    unfold A
    omega
  have h₄ := ray_inj hp (hw hx) hA h₁
  have h₅ := ray_inj hp (hw hy) hA h₂
  obtain ⟨a,b,c,d,e,f,hc,h⟩ := equation he
  let k := c*(x.re-y.re)
  let l := b*x.re+c*(x.im+y.im)+e
  let m := b*y.re+c*(x.im+y.im)+e
  let u := a*(x.re-y.re)
  have hk : k ≠ 0 := mul_ne_zero hc.ne' (sub_ne_zero.mpr hxy)
  have hh (z) (hz : z ∈ A) :
      (slope x z-m/k)*(slope y z-(-l/k)) = -(u*k+l*m)/k^2 := by
    have hw' : z ∈ W := (mem_erase.mp (mem_erase.mp hz).2).2
    apply bilinear hk
    exact paired (hp.re_ne (hw hx) (hA hz) (fun he => h₁ (he ▸ hz)))
      (hp.re_ne (hw hy) (hA hz) (fun he => h₂ (he ▸ hz)))
      (h _ hx) (h _ hy) (h _ hw')
  refine ⟨_,(m/k,-l/k),nonzero (by omega) h₄ h₅ hh,?_⟩
  apply hits_of_injection (D:=A) (f:=fun z => (slope x z,slope y z)) h₃.ge _ hh
  · exact fun _ hx _ hy he => h₄ hx hy (congrArg Prod.fst he)
  intro z hz
  exact mem_product.mpr ⟨Wiring.Edge.mem (i:=tick P x z)
    ⟨hw hx,hA hz,fun e => h₁ (e ▸ hz),rfl⟩,Wiring.Edge.mem (i:=tick P y z)
    ⟨hw hy,hA hz,fun e => h₂ (e ▸ hz),rfl⟩⟩

end Directions.SlopeSum
