module

public import Directions.Margin.Sift27Reject

/-!
# Coverage of the ordered edges incident to the marked set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

theorem row_accepted (h : Packing (codes P) T a q t) (hr : Rows P A a q R s r Y)
    (hs : Serves A T r Y t) (hq : 0 < q) (hu : 2*q ≤ 1)
    (hx : x ∈ A) (hy : y ∈ P) (hne : x ≠ y)
    (hn : (x,y) ∉ rejects P A (waste (codes P) T q t) Y) :
    R ≤ ‖y-x‖ ∧ ∃ d ∈ T, r x ≤ t d ∧ code (y-x) ∈ innerBall (codes P) t d := by
  have hnm : y ∉ misses P (waste (codes P) T q t) Y x :=
    fun hm => hn (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,hm⟩⟩)
  have hy' : y ∈ Y x := by
    by_contra he
    exact hnm (mem_union_left _ (mem_sdiff.mpr ⟨hy,he⟩))
  have hw : fan x y ∉ waste (codes P) T q t :=
    fun he => hnm (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm,hy⟩,he⟩))
  exact ⟨(mem_filter.mp ((hr.row x hx).sub hy')).2,
    h.serve hs hq hu hx hy' (code_sub_mem hy (hr.sub hx) hne.symm) hw⟩

theorem accepted_link (h : Packing (codes P) T a q t) (hr : Rows P A a q R s r Y)
    (hs : Serves A T r Y t) (hq : 0 < q) (hu : 2*q ≤ 1) (hR : 0 < R)
    (hx : x ∈ A) (hy : y ∈ P) (hne : x ≠ y)
    (hn : (x,y) ∉ rejects P A (waste (codes P) T q t) Y)
    (hn' : (y,x) ∉ rejects P A (waste (codes P) T q t) Y) :
    ∃ d ∈ T, (x,y) ∈ links P A r t R d := by
  obtain ⟨hlen,d,hd,ht,hc⟩ := row_accepted h hr hs hq hu hx hy hne hn
  rw [norm_sub_rev y x] at hlen
  rw [code_sub_swap y x] at hc
  refine ⟨d,hd,mem_filter.mpr ⟨mem_edges.mpr ⟨mem_long.mpr
    ⟨⟨hr.sub hx,hy,hne⟩,show R/2 < ‖x-y‖ by linarith⟩,hc⟩,Or.inl hx,fun _ => ht,?_⟩⟩
  intro hya
  obtain ⟨_,e,he,ht',hc'⟩ := row_accepted h hr hs hq hu hya (hr.sub hx) hne.symm hn'
  have heq : d = e := by
    by_contra hde
    exact disjoint_left.mp (h.disjoint hd he hde) hc hc'
  exact heq.symm ▸ ht'

theorem links_loss (hg : General P) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hs : Serves A T r Y t)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q) (hu : 2*q ≤ 1)
    (hm : (lines P).card ≤ 2 * P.card) :
    ((incident P A \ T.biUnion (links P A r t R)).card:ℝ) ≤
      8 * (a:ℝ)⁻¹ * (P.card:ℝ)^2 := by
  let F := rejects P A (waste (codes P) T q t) Y
  have hsub : (incident P A \ T.biUnion (links P A r t R)) ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨x,y⟩ he
    obtain ⟨hinc,hn⟩ := mem_sdiff.mp he
    obtain ⟨hdiag,hA⟩ := mem_filter.mp hinc
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hdiag
    by_contra hn'
    have h₁ : (x,y) ∉ F := fun h => hn' (mem_union_left _ h)
    have h₂ : (y,x) ∉ F := fun h =>
      hn' (mem_union_right _ (mem_image.mpr ⟨(y,x),h,rfl⟩))
    rcases hA with hx'|hy'
    · exact hn (mem_biUnion.mpr (accepted_link h hr hs hq hu hR hx' hy hne h₁ h₂))
    · obtain ⟨d,hd,he'⟩ := accepted_link h hr hs hq hu hR hy' hx hne.symm h₂ h₁
      exact hn (mem_biUnion.mpr ⟨d,hd,links_swap he'⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le (f:=Prod.swap) (s:=F)) F.card))
  have hc : (F.card:ℝ) ≤ _ := rejects_card hg h hr ha hq (by linarith) hm
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add]
  linarith

end Directions.BandGap.Sift
