module

public import Directions.Conic.PencilTotal
public import Directions.Conic.JetRays

/-!
# Small and large consecutive blocks of actual directions
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring
variable {E : Finset ℝ} {P : Finset ℂ} {a b c p : ℂ} {K i : ℕ}

def group (E : Finset ℝ) (K : ℕ) (x : ℝ) := rank E x / K

def belt (E : Finset ℝ) (K i : ℕ) := E.filter fun x => group E K x=i

theorem thin_group (hk : 0 < K) (hs : D ⊆ E) : Thin D (group E K) K := by
  intro j
  refine le_trans ?_ (le_of_eq (card_range K))
  apply card_le_card_of_injOn (fun x => rank E x % K)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact rank_recover (hs hx) (hs hy) (hx'.trans hy'.symm) he

theorem belt_card (hk : 0 < K) : (belt E K i).card ≤ K :=
  thin_group (D:=E) hk (fun _ h => h) i

def window (P : Finset ℂ) (L K i : ℕ) :=
  keys (belt (slopeSet P) K i) (group (slopeSet P) L)

theorem window_card (P : Finset ℂ) (i : ℕ) (hl : 0 < L) (hk : 0 < K) (hr : K ≤ R^5) :
    (window P L K i).card ≤ 64*L^2*(4*L^2+4096)*R^14 :=
  keys_card (Nat.pos_of_ne_zero (by rintro rfl; simp at hr; omega))
    ((belt_card hk).trans hr) (thin_group hl (filter_subset ..))

theorem slope_diff (hp : Regular P) (ha : a∈P) (hb : b∈P) (hc : c∈P)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    slope a b ≠ slope a c :=
  fun he => hbc (Jet.slope_injective hp ha (mem_erase.mpr ⟨hab.symm,hb⟩)
    (mem_erase.mpr ⟨hac.symm,hc⟩) he)

theorem visible {q : ℝ → ℕ}
    (hp : Regular P) (ha : a∈P) (hb : b∈P) (hc : c∈P) (ho : p∈P)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hap : a≠p) (hbp : b≠p) (hcp : c≠p)
    (hu : slope a b∈D) (hv : slope a c∈D) (hw : slope b c∈D)
    (he : slope a p∈D) (hf : slope b p∈D) (hg : slope c p∈D)
    (h₁ : q (slope a b)=q (slope b c)) (h₂ : q (slope a c)=q (slope b c)) :
    (slope a b,slope a p,slope b p) ∈ keys D q := by
  have huv := slope_diff hp ha hb hc hab hac hbc
  have huw : slope a b ≠ slope b c := by
    rw [slope_symm a b]
    exact slope_diff hp hb ha hc hab.symm hbc hac
  have hvw : slope a c ≠ slope b c := by
    rw [slope_symm a c,slope_symm b c]
    exact slope_diff hp hc ha hb hac.symm hbc.symm hab
  have hue := slope_diff hp ha hb ho hab hap hbp
  have hve := slope_diff hp ha hc ho hac hap hcp
  refine mem_keys hu hv hw he hf hg ⟨huv,huw,hvw,hue,hve⟩ h₁ h₂ ?_
  exact physical_hit (fun h => hab (hp.sep ha hb h)) (fun h => hac (hp.sep ha hc h))
    (fun h => hbc (hp.sep hb hc h)) (fun h => hap (hp.sep ha ho h))
    (fun h => hbp (hp.sep hb ho h)) (fun h => hcp (hp.sep hc ho h)) huv

theorem in_belt (ha : a∈P) (hb : b∈P) (hab : a≠b)
    (h : tick P a b / K = i) : slope a b ∈ belt (slopeSet P) K i :=
  mem_filter.mpr ⟨Jet.seen_sub ha (Jet.ray_mem hb hab),h⟩

theorem window_mem
    (hp : Regular P) (ha : a∈P) (hb : b∈P) (hc : c∈P) (ho : p∈P)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hap : a≠p) (hbp : b≠p) (hcp : c≠p)
    (hu : tick P a b / K = i) (hv : tick P a c / K = i) (hw : tick P b c / K = i)
    (he : tick P a p / K = i) (hf : tick P b p / K = i) (hg : tick P c p / K = i)
    (h₁ : tick P a b / L = tick P b c / L) (h₂ : tick P a c / L = tick P b c / L) :
    (slope a b,slope a p,slope b p) ∈ window P L K i :=
  visible hp ha hb hc ho hab hac hbc hap hbp hcp
    (in_belt ha hb hab hu) (in_belt ha hc hac hv) (in_belt hb hc hbc hw)
    (in_belt ha ho hap he) (in_belt hb ho hbp hf) (in_belt hc ho hcp hg) h₁ h₂

end Directions.ViewPencils
