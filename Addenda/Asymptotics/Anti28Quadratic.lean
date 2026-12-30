module

public import Addenda.Asymptotics.Anti28Frame

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Frame

variable {ι : Type*} {p : ι → V} {S : Finset ι} {r : ℕ} {F : V → ℝ}

def quad (F : V → ℝ) (X : V) :=
  F e₀ * (X 0*(X 0-X 1-X 2)) + F e₁ * (X 1*(X 1-X 0-X 2)) +
  F e₂ * (X 2*(X 2-X 0-X 1)) + F (e₁+e₂) * (X 1*X 2) +
  F (e₀+e₂) * (X 0*X 2) + F (e₀+e₁) * (X 0*X 1)

theorem quadratic (hf : Form r F) (hr : r=2) (X : V) : F X = quad F X := by
  induction hf with
  | zero => simp [quad]
  | constant => omega
  | add ha hb iha ihb =>
    simp only [quad] at *
    rw [iha hr,ihb hr]
    ring
  | smul c ha ih =>
    simp only [quad] at *
    rw [ih hr]
    ring
  | @step r f ha L _ =>
    have h₁ : r=1 := by omega
    subst r
    let M := fderiv ℝ f 0
    have he : f = M := funext (Plane.as_linear ha)
    rw [he]
    simp only [quad,map_add]
    have hlin (H : V →L[ℝ] ℝ) : H X =
        X 0 * H e₀ + X 1 * H e₁ + X 2 * H e₂ := by
      conv_lhs => rw [expand X]
      simp
    rw [hlin M,hlin L]
    ring

theorem two_lines (hg : NoThree p) (hs : 4<S.card) (hn : ∃ x, F x≠0)
    (hz : ∀ i∈S, F (p i)=0) {f g : V → ℝ} (hf : Form 1 f) (hg' : Form 1 g)
    (he : ∀ x, F x=f x * g x) : False := by
  obtain ⟨y,hy⟩ := hn
  rw [he] at hy
  obtain ⟨hf',hg''⟩ := mul_ne_zero_iff.mp hy
  let L := fderiv ℝ f 0
  let M := fderiv ℝ g 0
  let U := S.filter fun i => L (p i) = 0
  let W := S.filter fun i => M (p i) = 0
  have hU : U.card ≤ 2 := Plane.line_bound hg L
    ⟨y,fun h => hf' ((Plane.as_linear hf y).trans h)⟩
    (fun i hi => (mem_filter.mp hi).2)
  have hW : W.card ≤ 2 := Plane.line_bound hg M
    ⟨y,fun h => hg'' ((Plane.as_linear hg' y).trans h)⟩
    (fun i hi => (mem_filter.mp hi).2)
  have hu : S ⊆ U ∪ W := by
    intro i hi
    have ht := hz i hi
    rw [he,Plane.as_linear hf,Plane.as_linear hg'] at ht
    exact mem_union.mpr ((mul_eq_zero.mp ht).imp
      (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
  have hk := (card_le_card hu).trans (card_union_le U W)
  omega

theorem mixed (hg : NoThree p) (hs : 4<S.card)
    (hf : Form 2 F) (hn : ∃ x, F x≠0) (hz : ∀ i∈S, F (p i)=0)
    (h₀ : F e₀ = 0) (h₁ : F e₁ = 0) (h₂ : F e₂ = 0) :
    ∃ a b c : ℝ, a≠0 ∧ b≠0 ∧ c≠0 ∧
      ∀ X, F X = a * (X 1*X 2) + b * (X 0*X 2) + c * (X 0*X 1) := by
  let a := F (e₁+e₂)
  let b := F (e₀+e₂)
  let c := F (e₀+e₁)
  have he (X : V) : F X = a*(X 1*X 2) + b*(X 0*X 2) + c*(X 0*X 1) := by
    simpa [quad,h₀,h₁,h₂,a,b,c] using quadratic hf rfl X
  refine ⟨a,b,c,?_,?_,?_,he⟩
  · intro ha
    apply two_lines hg hs hn hz (Form.coord 0)
      (((Form.coord 2).smul b).add ((Form.coord 1).smul c))
    intro X
    rw [he,ha]
    ring
  · intro hb
    apply two_lines hg hs hn hz (Form.coord 1)
      (((Form.coord 2).smul a).add ((Form.coord 0).smul c))
    intro X
    rw [he,hb]
    ring
  intro hc
  apply two_lines hg hs hn hz (Form.coord 2)
    (((Form.coord 1).smul a).add ((Form.coord 0).smul b))
  intro X
  rw [he,hc]
  ring

theorem normal (hg : NoThree p) (hs : 4<S.card)
    (hf : Form 2 F) (hn : ∃ x, F x≠0) (hz : ∀ i∈S, F (p i)=0) :
    ∃ (M : V ≃ₗ[ℝ] V) (t : ℝ), t≠0 ∧
      ∀ X, F (M X) = t*(X 0*X 2 - X 1*X 1) := by
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp (show 1<S.card by omega)
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne (s:=S.erase i)
    (by rw [card_erase_of_mem hi]; omega) j
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  let M := ref (hg i j k hij hki.symm hkj.symm)
  let q := fun i => M.symm (p i)
  let hq : Chart p q :=
    ⟨M,fun _ => 1,fun _ => one_ne_zero,fun l => by simp [q]⟩
  let G := fun X => F (M X)
  have hG : Form 2 G := comp hf M.toLinearMap
  have hN : ∃ X, G X≠0 := by
    obtain ⟨Y,hY⟩ := hn
    exact ⟨M.symm Y,by simpa [G] using hY⟩
  have hZ : ∀ l∈S, G (q l)=0 := fun l hl => by simpa [G,q] using hz l hl
  have h₀ : G e₀ = 0 := by simpa [G,M,ref_apply,e₀] using hz i hi
  have h₁ : G e₁ = 0 := by simpa [G,M,ref_apply,e₁] using hz j hj
  have h₂ : G e₂ = 0 := by simpa [G,M,ref_apply,e₂] using hz k hk
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := mixed (hq.general hg) hs hG hN hZ h₀ h₁ h₂
  have hd : tri ![a,0,0] ![-a,-b,c] ![0,b,0] ≠ 0 := by
    simp [tri,ha,hb,hc]
  let L := ref hd
  refine ⟨L.trans M,a*b*c,mul_ne_zero (mul_ne_zero ha hb) hc,?_⟩
  intro X
  change G (L X) = _
  rw [he]
  simp [L,ref_apply]
  ring

end Frame
end Directions.Anti

