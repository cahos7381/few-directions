module

public import Directions.NearMinimum.ShortRowsThirds

/-!
# A general-position obstruction with four rows at budget n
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

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

theorem polygon_rows (hn : 8≤n) (hd : 6∣n-1) (hr : 1≤r) (hl : r≤6) :
    ∃ I T, Config (poly (n-1)) I T ∧ I.card=r ∧ (data (poly (n-1)) I T).card=n-4 := by
  have hh : 0<n-1 := by omega
  have h₆ : 0<6 := by decide
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq (show r≤(poly 6).card by rwa [card_roots h₆])
  obtain ⟨u,v,ht,hc,_⟩ := thirds hh (dvd_trans (by decide : 3∣6) hd)
    (ha.trans (divides h₆ hh hd)) ha
  have hg : General (poly (n-1)) :=
    Phase.UnitSet.general (fun _ hx => roots_unit hh hx)
  obtain ⟨I,T,cfg,hi,he'⟩ := indexed (L₀:=orbit u v A) hg (by
    intro a hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact ht x hx')
  rw [orbit_size,he] at hi
  obtain ⟨i,h₁⟩ := card_pos.mp (show 0<I.card by omega)
  have hb := cfg.base_card h₁
  rw [card_roots hh] at hb
  have hm := card_le_card (pair_sub (T:=T) (P:=poly (n-1)) i h₁)
  rw [he'] at hm
  refine ⟨I,T,cfg,hi,?_⟩
  rw [size,he']
  omega

theorem obstruction (hn : 8≤n) (hd : 6∣n-1) (hr : 1≤r) (hl : r≤6) :
    ∃ P A I T m, Exact P A n 1 m ∧ Config P I T ∧
      I.card=r ∧ (data P I T).card=n-4+r ∧ ¬ OnConic P := by
  obtain ⟨I,T,cfg,hi,hc⟩ := polygon_rows hn hd hr hl
  let A := RimRows.poly (n-1)
  have hh : 0<n-1 := by omega
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh hx
  obtain ⟨p,hp,hf⟩ := fresh_open A (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2))
    ⟨0,Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball,dist_zero_right] at hp
  have hg := Filling.general_fan hu hf.inj
  have hs : A.card=n-1 := card_roots hh
  have he : Exact (insert p A) A n 1 (lines (insert p A)).card := by
    apply exact_of_polygon (subset_insert ..) hg (by rw [card_insert_of_notMem hf.1];omega)
      rfl (by omega) (by omega) (by omega : 3≤n-1) (Subset.refl _) hu
    intro x hx hne
    rwa [(mem_insert.mp hx).resolve_right hne]

  refine ⟨_,_,I,T,_,he,cfg.extend_point hg,hi,?_,?_⟩
  · rw [cfg.fresh_count hg hf,hc,hi]
  intro h
  have ha := he.maximal _ (Subset.refl _) (card_le_card (subset_insert ..)) h
  exact hf.1 (ha ▸ mem_insert_self p A)


end Library

end CompleteViews

end Directions
