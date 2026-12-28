module

public import Directions.NearMinimum.LinearAdjoin

/-!
# A regular even polygon and arbitrarily many interior pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {h k : ℕ} {P A : Finset ℂ} {p x : ℂ}

structure Built (P : Finset ℂ) (h k : ℕ) : Prop where
  sub : roots h ⊆ P
  gen : General P
  symm : SymmetricAtZero P
  nz : 0 ∉ P
  disk : ∀ x ∈ P, x ∉ roots h → ‖x‖ < 1/2
  size : P.card = h+2*k
  dirs : (lines P).card = (k+1)*h+k^2

theorem built (hh : 6 ≤ h) (he : Even h) (k : ℕ) : ∃ P, Built P h k := by
  have hn : 0 < h := by omega
  induction k with
  | zero =>
    have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit hn hx
    have hr := OneLayer.of_dense hn (Subset.refl (roots h)) (by rw [card_roots hn];omega)
    refine ⟨roots h,Subset.refl _,hu.general,?_,fun hz => unit_ne (hu 0 hz) rfl,
      fun _ hx hn => (hn hx).elim,by simp [card_roots hn],?_⟩
    · intro x hx
      rwa [mem_roots hn,he.neg_pow,←mem_roots hn]
    simp [card_lines,hr.card hn]
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨p,hp,hf⟩ := fresh_open (insert 0 P) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2))
      ⟨0,Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball,dist_zero_right] at hp
    obtain ⟨hp',h₁,h₂⟩ := pair_notMem hP.symm hf
    refine ⟨insert (-p) (insert p P),
      hP.sub.trans ((subset_insert ..).trans (subset_insert ..)),
      general_pair hP.gen hP.symm hP.nz hf,?_,?_,?_,?_,?_⟩
    · intro x hx
      simp only [mem_insert] at hx ⊢
      rcases hx with rfl|rfl|hx
      · simp
      · exact Or.inl rfl
      exact Or.inr (Or.inr (hP.symm x hx))
    · simp [hP.nz,hp'.symm,Ne.symm (neg_ne_zero.mpr hp')]
    · intro x hx hne
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · rwa [norm_neg]
      · exact hp
      exact hP.disk _ hx hne
    · rw [card_insert_of_notMem h₂,card_insert_of_notMem h₁,hP.size]
      omega
    rw [pair_count hP.symm hP.nz hf,hP.size,hP.dirs]
    ring

theorem Built.erase (hP : Built P h k) (hh : 6 ≤ h) (hx : x ∈ roots h) :
    codes (P.erase x) = codes P := by
  have hn : 0 < h := by omega
  have hd := OneLayer.of_dense hn (show (roots h).erase x ⊆ roots h from erase_subset ..)
    (by have := card_erase_add_one hx;rw [card_roots hn] at this;omega)
  have hr := OneLayer.of_dense hn (Subset.refl (roots h)) (by rw [card_roots hn];omega)
  have hu := unit_ne (roots_unit hn hx)
  have hs := erase_subset x P
  have hf (y) (hy : y ∈ P) (hne : x ≠ y) : code (x-y) ∈ codes (P.erase x) := by
    by_cases he : -y = x
    · have hy' : y ∈ roots h := by
        have ht : -x ∈ roots h := by
          by_cases hi : -x ∈ roots h
          · exact hi
          have := hP.disk _ (hP.symm x (hP.sub hx)) hi
          rw [norm_neg,roots_unit hn hx] at this
          norm_num at this
        rwa [←he,neg_neg] at ht
      have hh' := code_sub_mem hx hy' hne
      rw [hr.dirs,←hd.dirs] at hh'
      exact codes_mono (erase_subset_erase _ hP.sub) hh'
    have ht : -x ∈ P.erase x := mem_erase.mpr
      ⟨fun e => hu (neg_eq_self.mp e),hP.symm _ (hP.sub hx)⟩
    have hy' : -y ∈ P.erase x := mem_erase.mpr ⟨he,hP.symm _ hy⟩
    have := code_sub_mem ht hy' (neg_inj.not.mpr hne)
    rwa [neg_sub_neg,code_sub_swap] at this
  refine Subset.antisymm (codes_mono hs) ?_
  intro d hd'
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_codes.mp hd'
  by_cases he : a = x
  · subst a;exact hf _ hb hab
  by_cases he' : b = x
  · subst b;rw [code_sub_swap];exact hf _ ha hab.symm
  exact code_sub_mem (mem_erase.mpr ⟨he,ha⟩) (mem_erase.mpr ⟨he',hb⟩) hab

theorem circle_determines (ha : 5 ≤ (P ∩ A).card) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hq : OnConic P) : ∀ x ∈ P, ‖x‖ = 1 := by
  obtain ⟨a,b,c,d,e,f,hn,h⟩ := hq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := circle_unique ha
    (fun x hx => hu x (mem_inter.mp hx).2) (fun x hx => h x (mem_inter.mp hx).1)
  have hc : a ≠ 0 := by intro he;simp [he] at hn
  intro x hx
  have ht : x.re^2+x.im^2 = 1 := by
    apply mul_left_cancel₀ hc
    linear_combination h x hx
  have he := normSq_eq_norm_sq x
  rw [normSq_apply] at he
  nlinarith [norm_nonneg x]

/-- The marked polygon is the unique largest conic subset. -/
structure Marked (P A : Finset ℂ) (n k m : ℕ) : Prop where
  sub : A ⊆ P
  size : P.card = n
  dirs : (lines P).card = m
  hull : A.card+k = n
  vertex : ∀ x ∈ A, Vertex A x
  inner : (innerPoints P).card = k
  circular : ∀ x ∈ A, ‖x‖ = 1
  maximal : ∀ B ⊆ P, A.card ≤ B.card → OnConic B → B = A

structure Exact (P A : Finset ℂ) (n k m : ℕ) : Prop extends Marked P A n k m where
  gen : General P

theorem marked_of_polygon {n m t : ℕ}
    (hs : A ⊆ P) (hn : P.card = n) (hm : (lines P).card = m)
    (ha : A.card+k = n) (hl : k+5 ≤ A.card)
    (ht : 3 ≤ t) (hr : roots t ⊆ A)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (hd : ∀ x ∈ P, x ∉ A → ‖x‖ < 1/2) : Marked P A n k m := by
  have he (x) (hx : x ∈ P) : ‖x‖ ≤ 1 := by
    by_cases hh : x ∈ A
    · exact (hu _ hh).le
    exact (hd _ hx hh).le.trans (by norm_num)
  have h₀ := card_sdiff_add_card_eq_card hs
  refine ⟨hs,hn,hm,ha,fun _ hx => extreme_of_unit (fun _ h => (hu _ h).le) hx (hu _ hx),?_,hu,?_⟩
  · have hh : innerPoints P = P \ A := by
      ext x
      rw [mem_sdiff]
      refine ⟨fun hx => ⟨(mem_inner.mp hx).1,fun ha =>
        inner_not_vertex hx (extreme_of_unit he (hs ha) (hu _ ha))⟩,?_⟩
      rintro ⟨hx,hx'⟩
      exact mem_inner.mpr ⟨hx,interior_maximal (ball_subset_hull ht (hr.trans hs))
        Metric.isOpen_ball (by rw [Metric.mem_ball,dist_zero_right];exact hd _ hx hx')⟩
    rw [hh]
    omega
  intro B hb hc hq
  have h₁ : B \ A ⊆ P \ A := sdiff_subset_sdiff hb (Subset.refl _)
  have h₂ := card_le_card h₁
  have h₃ := card_sdiff_add_card_inter B A
  have h₄ := circle_determines (by omega : 5 ≤ (B ∩ A).card) hu hq
  apply eq_of_subset_of_card_le _ hc
  intro x hx
  by_contra hh
  have := hd x (hb hx) hh
  rw [h₄ _ hx] at this
  norm_num at this

theorem exact_of_polygon {n m t : ℕ}
    (hs : A ⊆ P) (hg : General P) (hn : P.card = n) (hm : (lines P).card = m)
    (ha : A.card+k = n) (hl : k+5 ≤ A.card)
    (ht : 3 ≤ t) (hr : roots t ⊆ A)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (hd : ∀ x ∈ P, x ∉ A → ‖x‖ < 1/2) : Exact P A n k m := by
  exact ⟨marked_of_polygon hs hn hm ha hl ht hr hu hd,hg⟩

theorem even_model (hh : 6 ≤ h) (he : Even h) (hk : 2*k+5 ≤ h) :
    ∃ P A, Exact P A (h+2*k) (2*k) ((k+1)*h+k^2) := by
  obtain ⟨P,hP⟩ := built hh he k
  have h₀ : 0 < h := by omega
  exact ⟨P,roots h,exact_of_polygon hP.sub hP.gen hP.size hP.dirs
    (by rw [card_roots h₀]) (by rwa [card_roots h₀]) (by omega : 3 ≤ h) (Subset.refl _)
    (fun _ hx => roots_unit h₀ hx) hP.disk⟩

theorem odd_model (hh : 6 ≤ h) (he : Even h) (hk : 2*k+6 ≤ h) :
    ∃ P A, Exact P A (h-1+2*k) (2*k) ((k+1)*h+k^2) := by
  obtain ⟨P,hP⟩ := built hh he k
  have h₀ : 0 < h := by omega
  obtain ⟨t,ht⟩ := he
  have ht' : 0 < t := by omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (roots t).card < (roots h).card by rw [card_roots h₀,card_roots ht'];omega)
  have hr : roots t ⊆ (roots h).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨fun h => hx' (h ▸ hy),?_⟩
    rw [mem_roots ht'] at hy
    rw [mem_roots h₀,ht,pow_add,hy,one_mul]
  have h₁ := card_erase_add_one hx
  rw [card_roots h₀] at h₁
  have h₂ := card_erase_add_one (hP.sub hx)
  rw [hP.size] at h₂
  refine ⟨P.erase x,(roots h).erase x,exact_of_polygon (erase_subset_erase x hP.sub)
    (hP.gen.mono (erase_subset ..)) (by omega) ?_ (by omega) (by omega) (by omega : 3 ≤ t) hr
    (fun _ hy => roots_unit h₀ (mem_erase.mp hy).2) ?_⟩
  · rw [card_lines,hP.erase hh hx,←card_lines,hP.dirs]
  intro y hy hn
  obtain ⟨hn',hy⟩ := mem_erase.mp hy
  exact hP.disk _ hy (fun h => hn (mem_erase.mpr ⟨hn',h⟩))

end LinearBound

end Directions
