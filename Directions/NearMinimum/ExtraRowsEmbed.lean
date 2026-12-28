module

public import Directions.NearMinimum.ExtraRowsPaint

/-!
# Realizing the rows after optionally omitting a vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ManyRim

open Views Views.Spread Observers LinearBound CompleteViews RimRows
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d h g l : ℕ}
    {V Z : Finset (ℂ × ℂ)} {e e' : ℂ × ℂ}
namespace Family
variable (fr : Family h U V v x)
include fr

theorem realize (hp : Built P h t) (he : Even h) (hb : (poly h).erase x ⊆ B)
    (hsub : B ⊆ P) :
    ∃ I T, Config B I T ∧ I.card = (mirror V).card ∧
      (data B I T).card ≤ U.card*h + t*(2*V.card) := by
  obtain ⟨f,hf,hg⟩ := enumerate (mirror V)
  let J := range (mirror V).card
  have ht (i) (hi : i ∈ J) : f i ∈ mirror V := hg ▸ mem_image_of_mem f hi
  let T (i : ℕ) := row v (f i)
  refine ⟨J,T,⟨hp.gen.mono hsub,?_,?_⟩,card_range _,?_⟩
  · intro i hi
    have ha := fr.proper _ (ht i hi)
    have hw (z) (hz : z ∈ (T i).pts) : z ∈ B := hb (mem_erase.mpr
      ⟨fun he => fr.avoids _ (ht i hi) (he ▸ hz),Tri.mem ha hz⟩)
    exact ⟨hw _ (by simp [Tri.pts]),hw _ (by simp [Tri.pts]),hw _ (by simp [Tri.pts]),
      ha.2.2.2⟩
  · intro i hi j hj h
    exact hf hi hj (row_inj (unit_ne (roots_unit fr.pos (fr.proper _ (ht i hi)).1)) h)
  rw [size]
  apply le_trans _ (size_union U V hp fr.pos v)
  apply card_le_card
  intro w hw
  obtain ⟨⟨i,z⟩,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hz,hn⟩ := at_row.mp ha
  exact fr.paint hp he (ht i hi) (hsub hz) hn

end Family

theorem modeled (hh : 7 ≤ h) (he : Even h) (hk : 2*t+6 ≤ h)
    (hl : 2*(l+2) ≤ h) (hs : r+l*(2*(l+2)) ≤ l*h) (ht : Even r)
    (hn : h+2*t=n+n%2) :
    ∃ P A I T m, Exact P A n (2*t) m ∧ Config P I T ∧ I.card=r ∧
      (data P I T).card ≤ l*h+t*r := by
  have h₀ : 0<h := by omega
  obtain ⟨j,hj⟩ := (show Even h from he)
  have hj' : 0<j := by omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly j).card < (poly h).card by rw [card_roots h₀,card_roots hj'];omega)
  have hr : poly j ⊆ (poly h).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨fun h => hx' (h ▸ hy),?_⟩
    rw [mem_roots hj'] at hy
    rw [mem_roots h₀,hj,pow_add,hy,one_mul]
  obtain ⟨U,V,v,fr,hu,hv,hw⟩ := arrange hl he hs ht x
  obtain ⟨P,hP⟩ := built (by omega : 6≤h) he t
  by_cases hev : n%2=0
  · obtain ⟨I,T,cfg,hc,hc'⟩ := fr.realize hP he ((erase_subset ..).trans hP.sub) (Subset.refl _)
    refine ⟨P,poly h,I,T,_,exact_of_polygon hP.sub hP.gen (by rw [hP.size];omega) hP.dirs
      (by rw [card_roots h₀];omega) (by rw [card_roots h₀];omega)
      (by omega : 3≤h) (Subset.refl _) (fun _ hy => roots_unit h₀ hy) hP.disk,
      cfg,hc.trans hv,by rwa [hu,←hw] at hc'⟩
  have h₁ := card_erase_add_one hx
  rw [card_roots h₀] at h₁
  have h₂ := card_erase_add_one (hP.sub hx)
  rw [hP.size] at h₂
  obtain ⟨I,T,cfg,hc,hc'⟩ := fr.realize hP he (erase_subset_erase x hP.sub) (erase_subset ..)
  refine ⟨P.erase x,(poly h).erase x,I,T,(t+1)*h+t^2,
    exact_of_polygon (erase_subset_erase x hP.sub)
    (hP.gen.mono (erase_subset ..)) (by omega) ?_ (by omega) (by omega)
    (by omega : 3≤j) hr (fun _ hy => roots_unit h₀ (mem_erase.mp hy).2) ?_,
    cfg,hc.trans hv,by rwa [hu,←hw] at hc'⟩
  · rw [card_lines,hP.erase (by omega) hx,←card_lines,hP.dirs]
  intro y hy hne
  obtain ⟨hn',hy⟩ := mem_erase.mp hy
  exact hP.disk _ hy (fun h => hne (mem_erase.mpr ⟨hn',h⟩))

end ManyRim

end Directions
