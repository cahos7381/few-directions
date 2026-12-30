/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.Contacts
public import Cotangent.Galois

/-!
# A weighted sign descent through powers of two
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

variable {A B s : ℂ} {S : Finset ℂ}

theorem off (hp : ‖p‖ ≠ 1) : p*conj p ≠ 1 := by
  intro e
  have h := congrArg norm e
  rw [norm_mul,Complex.norm_conj,norm_one] at h
  apply hp
  nlinarith [norm_nonneg p]

theorem chord_y (hc : Through p x y) : y*(1-x*conj p) = p-x := by
  unfold Through at hc
  linear_combination -hc

theorem quadratic_case (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hs : s ≠ 0)
    (hT : t*t = 1) (hS : S ⊆ hits h p) (hc : 2 < S.card)
    (he : ∀ x ∈ S, A+(s*x)*(t*partner p x)*B = s*x + t*partner p x) :
    s = t ∧ A = t*p ∧ B = t*conj p := by
  let c₂ := s*conj p-s*t*B
  let c₁ := -A*conj p-s+s*t*B*p+t
  let c₀ := A-t*p
  have h (x) (hx : x ∈ S) : c₂*x^2+c₁*x+c₀ = 0 := by
    unfold c₂ c₁ c₀
    linear_combination (1-x*conj p)*(he x hx) -
      (s*t*B*x-t)*chord_y (hit_chord hh ho (hS hx))
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  obtain ⟨h₂,h₁,h₀⟩ := Grid.quadratic_vanish hxy hxz hyz (h x hx) (h y hy) (h z hz)
  unfold c₂ at h₂
  unfold c₁ at h₁
  unfold c₀ at h₀
  have hb : conj p = t*B := by
    apply mul_left_cancel₀ hs
    linear_combination h₂
  refine ⟨?_,sub_eq_zero.mp h₀,by rw [hb,←mul_assoc,hT,one_mul]⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-t)*(p*conj p-1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr (off ho))
  linear_combination h₁ + p*h₂ + conj p*h₀

theorem sign_pinned (ht : t*t = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hn : y ≠ -x)
    (hx' : x^m = 1 ∨ x^m = -1) (hy' : y^m = 1 ∨ y^m = -1)
    (hc : Through p x y) (he : t*p + x^(m+1)*y^(m+1)*(t*conj p) = x^(m+1)+y^(m+1))
    (ho : ‖p‖ ≠ 1) : x^m = t ∧ y^m = t := by
  have ht' : t = 1 ∨ t = -1 := sq_eq_one_iff.mp ((sq t).trans ht)
  have h (a : ℂ) (ha : a = 1 ∨ a = -1) : a = t ∨ a = -t := by
    rcases ht' with ht'|ht' <;> rw [ht'] <;> simp [ha,or_comm]
  rw [pow_succ,pow_succ] at he
  rcases h _ hx' with ha|ha <;> rcases h _ hy' with hb|hb
  · exact ⟨ha,hb⟩
  all_goals
    rw [ha,hb] at he
    have ht0 : t ≠ 0 := by intro e;simp [e] at ht
    have hu := congrArg (· * t) ht
    simp only [one_mul] at hu
    unfold Through at hc
  · exfalso
    have e : p = x := by
      apply mul_left_cancel₀ ht0
      linear_combination (t*hc+he+x*y*conj p*hu)/2
    exact hy (by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (off ho))
      rw [←e] at hc
      linear_combination hc)
  · exfalso
    have e : p = y := by
      apply mul_left_cancel₀ ht0
      linear_combination (t*hc+he+x*y*conj p*hu)/2
    exact hx (by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (off ho))
      rw [←e] at hc
      linear_combination hc)
  exfalso
  apply hn
  apply eq_neg_iff_add_eq_zero.mpr
  apply mul_left_cancel₀ ht0
  linear_combination (he-t*hc-x*y*conj p*hu)/2

theorem transfer (hh : 0<h) {e : ℕ} (hc : e.Coprime h) (ho : ‖p‖≠1) :
    ∃ A B : ℂ, ∀ x∈hits h p,
      A+x^e*(partner p x)^e*B=x^e+(partner p x)^e := by
  obtain ⟨σ,hσ⟩ := power_galois hh hc
  refine ⟨σ p, σ (conj p), ?_⟩
  intro x hx
  obtain ⟨hx',hy,_⟩ := mem_hits.mp hx
  have he := congrArg σ (show p+x*partner p x*conj p=x+partner p x from hit_chord hh ho hx)
  rwa [map_add,map_add,map_mul,map_mul,hσ _ hx',hσ _ hy] at he

section
variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ}

def halfClass (T : Finset ι) (y : ι → ℂ) (m : ℕ) (t : ℂ) : Finset ι :=
  T.filter fun i => y i ^ m = t

def cell (T : Finset ι) (x y : ι → ℂ) (m : ℕ) (s t : ℂ) : Finset ι :=
  halfClass (halfClass T y m t) x m s

theorem mem_cell {i : ι} : i ∈ cell T x y m s t ↔ i ∈ T ∧ x i^m = s ∧ y i^m = t := by
  simp only [cell, halfClass, mem_filter]
  tauto

theorem cut (hm : 0 < m) (hy : ∀ i ∈ T, y i ∈ roots (2*m)) :
    (halfClass T y m 1).card + (halfClass T y m (-1)).card = T.card := by
  have he : halfClass T y m (-1) = T.filter fun i => ¬ y i^m = 1 := by
    ext i
    simp only [halfClass, mem_filter]
    exact and_congr_right fun hi => ⟨fun h => by rw [h]; norm_num,
      fun h => (Polar.half_sign hm (hy i hi)).resolve_left h⟩
  rw [he]
  exact card_filter_add_card_filter_not _

end

def sector (m : ℕ) (p s t : ℂ) := cell (hits (2*m) p) id (partner p) m s t

def diagonalWeight (m : ℕ) (p s : ℂ) := weight p (sector m p s s)

theorem many_lines (hv : ∀ x ∈ V, partner p (partner p x)=x)
    (hn : 2<weight p V) : ∃ x∈V, ∃ y∈V, y≠x ∧ y≠partner p x := by
  unfold weight at hn
  have hle := card_filter_le V (fun x => partner p x=x)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<V.card by omega)
  refine ⟨x,hx,?_⟩
  by_contra! h
  have hs : V ⊆ {x,partner p x} := by
    intro y hy
    simp only [mem_insert,mem_singleton]
    exact (eq_or_ne y x).imp_right (h y hy)
  by_cases ht : partner p x=x
  · rw [ht,pair_eq_singleton] at hs
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  have he : (V.filter fun y => partner p y=y)=∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rcases mem_insert.mp (hs hy) with rfl|h'
    · exact ht he
    rw [mem_singleton] at h'
    rw [h',hv x hx] at he
    exact ht he.symm
  rw [he,card_empty,add_zero] at hn
  exact hn.not_ge ((card_le_card hs).trans card_le_two)

theorem sign_sum (hm : 0<m) (p : ℂ) :
    weight p (hits (2*m) p)= diagonalWeight m p 1 + diagonalWeight m p (-1) +
      (sector m p 1 (-1)).card + (sector m p (-1) 1).card := by
  have hc := cut (T:=hits (2*m) p) (y:=partner p) hm
    (fun _ hx => (mem_hits.mp hx).2.1)
  have hf (t : ℂ) : (sector m p 1 t).card + (sector m p (-1) t).card =
      (halfClass (hits (2*m) p) (partner p) m t).card :=
    cut (y:=id) hm (fun _ hx => (mem_hits.mp (mem_filter.mp hx).1).1)
  have h₁ := hf 1
  have h₂ := hf (-1)
  let U := (hits (2*m) p).filter fun x => partner p x = x
  have hu := cut (T:=U) (y:=id) hm (fun _ hx => (mem_hits.mp (mem_filter.mp hx).1).1)
  have he (s : ℂ) : halfClass U id m s =
      (sector m p s s).filter fun x => partner p x = x := by
    ext x
    simp only [U,sector,halfClass,mem_filter,mem_cell,id_eq]
    by_cases hh : partner p x = x
    · simp [hh]
    simp [hh]
  rw [he,he] at hu
  unfold U at hu
  unfold diagonalWeight weight sector at *
  omega

theorem identify_chart {A₀ B₀ u v : ℂ}
    (hs : a*a=1) (hx : Through p x u) (hy : Through p y v) (h₁ : y≠x) (h₂ : y≠u)
    (he : A₀+(a*x)*(a*u)*B₀=a*x+a*u) (hf : A₀+(a*y)*(a*v)*B₀=a*y+a*v) :
    A₀=a*p ∧ B₀=a*conj p := by
  have hn := sub_ne_zero.mpr (different hx hy h₁ h₂)
  unfold Through at *
  have hb : B₀=a*conj p := by
    apply mul_left_cancel₀ hn
    linear_combination he-hf-a*hx+a*hy-(x*u-y*v)*B₀*hs
  refine ⟨?_,hb⟩
  linear_combination he-a*hx-x*u*B₀*hs-x*u*hb

theorem weighted_coset (hm : 0<m) (he : Even m) (ho : ‖p‖≠1)
    (hn : 8<weight p (hits (2*m) p)) :
    ∃ t : ℂ, ∀ x∈hits (2*m) p, x^m=t ∧ (partner p x)^m=t := by
  have hh : 0<2*m := by omega
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  have ht := tangent_bound ho (T:=hits (2*m) p) (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
  obtain ⟨A₀,B₀,h⟩ := transfer hh hc ho
  have hi {x a b : ℂ} (hx : x∈sector m p a b) :
      A₀+(a*x)*(b*partner p x)*B₀=a*x+b*partner p x := by
    obtain ⟨hx,hu,hv⟩ := mem_cell.mp hx
    simp only [id_eq] at hu
    simpa only [pow_succ,hu,hv] using h x hx
  have hf (a b : ℂ) (ha : a≠0) (hb : b*b=1) (hn : a≠b) :
      (sector m p a b).card ≤ 2 := by
    by_contra! hc'
    exact hn (quadratic_case hh ho ha hb (fun _ hx => (mem_cell.mp hx).1) hc'
      (fun _ hx => hi hx)).1
  have h₁ := hf 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hf (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  rw [sign_sum hm] at hn
  obtain ⟨a,ha,hb⟩ : ∃ a : ℂ, a*a=1 ∧ 2<diagonalWeight m p a := by
    by_cases hd : 2<diagonalWeight m p 1
    · exact ⟨1,by norm_num,hd⟩
    exact ⟨-1,by norm_num,by omega⟩
  obtain ⟨x,hx,y,hy,hxy,hyx⟩ := many_lines
    (fun _ hu => (swap_hit hh ho (mem_cell.mp hu).1).2) hb
  obtain ⟨rfl,rfl⟩ := identify_chart ha (hit_chord hh ho (mem_cell.mp hx).1)
    (hit_chord hh ho (mem_cell.mp hy).1) hxy hyx (hi hx) (hi hy)
  refine ⟨a,?_⟩
  intro x hx
  obtain ⟨hr,hu,hv⟩ := mem_hits.mp hx
  exact sign_pinned ha (unit_ne (roots_unit hh hr)) (unit_ne (roots_unit hh hu)) hv
    (half_sign hm hr) (half_sign hm hu) (hit_chord hh ho hx) (h x hx) ho

end Cotangent
