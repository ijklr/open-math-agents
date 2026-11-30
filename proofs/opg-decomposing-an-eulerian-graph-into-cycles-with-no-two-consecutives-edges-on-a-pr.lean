import OMAStatements.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

namespace SabidussiProof

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

abbrev F := ZMod 2 × ZMod 2

def q (a : F) : ZMod 2 := a.1 * a.2

def br (a b : F) : ZMod 2 := a.1 * b.2 + a.2 * b.1

def rho (a : F) : F := (a.2, a.1 + a.2)

def rho2 (a : F) : F := rho (rho a)

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by decide +revert

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma zmod2_add_one_ne_self (a : ZMod 2) : a + 1 ≠ a := by
  revert a; decide

lemma f_add_self (a : F) : a + a = 0 := by decide +revert

lemma q_zero : q 0 = 0 := by decide

lemma q_add (a b : F) : q (a + b) = q a + q b + br a b := by decide +revert

lemma br_comm (a b : F) : br a b = br b a := by decide +revert

lemma br_zero_left (b : F) : br 0 b = 0 := by decide +revert

lemma br_zero_right (a : F) : br a 0 = 0 := by decide +revert

lemma br_add_left (a₁ a₂ b : F) : br (a₁ + a₂) b = br a₁ b + br a₂ b := by decide +revert

lemma br_add_right (a b₁ b₂ : F) : br a (b₁ + b₂) = br a b₁ + br a b₂ := by decide +revert

lemma br_sum_left {ι : Type*} (s : Finset ι) (f : ι → F) (b : F) :
    br (∑ i ∈ s, f i) b = ∑ i ∈ s, br (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, br_add_left, ih]

lemma br_sum_right {ι : Type*} (a : F) (s : Finset ι) (g : ι → F) :
    br a (∑ i ∈ s, g i) = ∑ i ∈ s, br a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right]
  | insert b s hb ih => simp [Finset.sum_insert hb, br_add_right, ih]

lemma rho_zero : rho 0 = 0 := by decide

lemma rho2_zero : rho2 0 = 0 := by decide

lemma rho_add (a b : F) : rho (a + b) = rho a + rho b := by decide +revert

lemma rho2_add (a b : F) : rho2 (a + b) = rho2 a + rho2 b := by decide +revert

lemma rho_ne_zero {a : F} (h : a ≠ 0) : rho a ≠ 0 := by
  revert a h; decide

lemma rho2_ne_zero {a : F} (h : a ≠ 0) : rho2 a ≠ 0 := by
  revert a h; decide

lemma rho_add_rho2_add_self (a : F) : rho a + (rho2 a + a) = 0 := by decide +revert

lemma even_nsmul_F {n : ℕ} (h : Even n) (a : F) : n • a = 0 := by
  rcases h with ⟨k, rfl⟩
  rw [add_nsmul, f_add_self]

lemma odd_nsmul_F {n : ℕ} (h : Odd n) (a : F) : n • a = a := by
  rcases h with ⟨k, rfl⟩
  rw [add_nsmul, two_mul, add_nsmul, f_add_self, zero_add, one_nsmul]

lemma q_sum {α : Type*} [LinearOrder α] (s : Finset α) (f : α → F) :
    q (∑ i ∈ s, f i) =
      ∑ i ∈ s, q (f i) + ∑ i ∈ s, ∑ j ∈ s.filter (· < i), br (f i) (f j) := by
  induction s using Finset.induction_on_max with
  | empty => simp [q_zero]
  | insert a s ha ih =>
    have ha_not : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert ha_not, q_add, ih, br_sum_right]
    rw [Finset.sum_insert ha_not, Finset.sum_insert ha_not]
    have hfilt_a : (insert a s).filter (· < a) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    have hfilt_s : ∀ i ∈ s, (insert a s).filter (· < i) = s.filter (· < i) := by
      intro i hi
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact (lt_asymm hlt (ha i hi)).elim
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    have hsum_s : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (· < i), br (f i) (f j) =
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), br (f i) (f j) :=
      Finset.sum_congr rfl fun i hi => by rw [hfilt_s i hi]
    rw [hfilt_a, hsum_s]
    ring

lemma univ_F_eq : (Finset.univ : Finset F) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide

lemma zmod2_four_eq (a b c d : ZMod 2)
    (h1 : a + b + c + d = 0)
    (h2 : c + d = 0)
    (h3 : b + d = 0)
    (h4 : d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  revert a b c d h1 h2 h3 h4; decide

lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma four_color_parity {E : Type} [DecidableEq E] (S : Finset E) (χ : E → F)
    (hcard : Even S.card)
    (hsum : ∑ e ∈ S, χ e = 0)
    (hq : ∑ e ∈ S, q (χ e) = 0) :
    ∀ c : F, Even (S.filter fun e => χ e = c).card := by
  let p : F → ZMod 2 := fun c => ((S.filter fun e => χ e = c).card : ZMod 2)
  have h1 : ∑ c : F, p c = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset F))
      (g := χ) (f := fun _ => (1 : ZMod 2)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
    rw [hfib]
    exact (zmod2_natCast_eq_zero_iff S.card).mpr hcard
  have h2 : ∑ c : F, p c * c.1 = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset F))
      (g := χ) (f := fun e => (χ e).1) (fun _ _ => Finset.mem_univ _)
    have hsum1 : ∑ e ∈ S, (χ e).1 = 0 := by
      have := congrArg Prod.fst hsum
      simpa [Prod.fst_sum] using this
    rw [hsum1] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : ∑ e ∈ S.filter (fun e => χ e = c), (χ e).1 =
        ∑ _e ∈ S.filter (fun e => χ e = c), c.1 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ c : F, p c * c.2 = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset F))
      (g := χ) (f := fun e => (χ e).2) (fun _ _ => Finset.mem_univ _)
    have hsum2 : ∑ e ∈ S, (χ e).2 = 0 := by
      have := congrArg Prod.snd hsum
      simpa [Prod.snd_sum] using this
    rw [hsum2] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : ∑ e ∈ S.filter (fun e => χ e = c), (χ e).2 =
        ∑ _e ∈ S.filter (fun e => χ e = c), c.2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ c : F, p c * q c = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset F))
      (g := χ) (f := fun e => q (χ e)) (fun _ _ => Finset.mem_univ _)
    rw [hq] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : ∑ e ∈ S.filter (fun e => χ e = c), q (χ e) =
        ∑ _e ∈ S.filter (fun e => χ e = c), q c := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [univ_F_eq] at h1 h2 h3 h4
  have hne01 : ((0 : ZMod 2), (0 : ZMod 2)) ∉ ({(0, 1), (1, 0), (1, 1)} : Finset F) := by decide
  have hne10 : ((0 : ZMod 2), (1 : ZMod 2)) ∉ ({(1, 0), (1, 1)} : Finset F) := by decide
  have hne11 : ((1 : ZMod 2), (0 : ZMod 2)) ∉ ({(1, 1)} : Finset F) := by decide
  simp only [Finset.sum_insert hne01, Finset.sum_insert hne10, Finset.sum_insert hne11,
    Finset.sum_singleton, q, mul_zero, mul_one, zero_add] at h1 h2 h3 h4
  have h1' : p (0, 0) + p (0, 1) + p (1, 0) + p (1, 1) = 0 := by
    simpa [add_assoc] using h1
  have hall := zmod2_four_eq (p (0, 0)) (p (0, 1)) (p (1, 0)) (p (1, 1)) h1' h2 h3 h4
  intro c
  rw [← zmod2_natCast_eq_zero_iff]
  change p c = 0
  rcases c with ⟨c1, c2⟩
  rcases zmod2_cases c1 with rfl | rfl <;> rcases zmod2_cases c2 with rfl | rfl
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2

-- Elementary ZMod 2 Chevalley-Warning

def DependsOn {α : Type*} (D : Finset α) (f : (α → ZMod 2) → ZMod 2) : Prop :=
  ∀ x y, (∀ a ∈ D, x a = y a) → f x = f y

def HasDeg {α : Type*} (k : ℕ) (f : (α → ZMod 2) → ZMod 2) : Prop :=
  ∃ L : List (Finset α × ((α → ZMod 2) → ZMod 2)),
    (∀ p ∈ L, p.1.card ≤ k ∧ DependsOn p.1 p.2) ∧
    (∀ x, f x = (L.map fun p => p.2 x).sum)

lemma HasDeg.const {α : Type*} (c : ZMod 2) : HasDeg 0 (fun _ : α → ZMod 2 => c) := by
  refine ⟨[(∅, fun _ => c)], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, fun _ _ _ => rfl⟩
  · intro x
    simp

lemma HasDeg.coord {α : Type*} (a : α) : HasDeg 1 (fun x : α → ZMod 2 => x a) := by
  refine ⟨[({a}, fun x => x a)], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, fun x y h => h a (Finset.mem_singleton_self a)⟩
  · intro x
    simp

lemma HasDeg.mono {α : Type*} {k₁ k₂ : ℕ} {f : (α → ZMod 2) → ZMod 2}
    (hk : k₁ ≤ k₂) (hf : HasDeg k₁ f) : HasDeg k₂ f := by
  rcases hf with ⟨L, hL, hsum⟩
  exact ⟨L, fun p hp => ⟨le_trans (hL p hp).1 hk, (hL p hp).2⟩, hsum⟩

lemma HasDeg.add {α : Type*} {k : ℕ} {f g : (α → ZMod 2) → ZMod 2}
    (hf : HasDeg k f) (hg : HasDeg k g) : HasDeg k (fun x => f x + g x) := by
  rcases hf with ⟨L₁, hL₁, hsum₁⟩
  rcases hg with ⟨L₂, hL₂, hsum₂⟩
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hL₁ p hp
    · exact hL₂ p hp
  · intro x
    rw [List.map_append, List.sum_append, ← hsum₁ x, ← hsum₂ x]

lemma list_sum_mul_left (c : ZMod 2) (L : List (ZMod 2)) :
    (L.map (fun b => c * b)).sum = c * L.sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih, mul_add]

lemma list_sum_flatMap_mul {ι₁ ι₂ : Type*} (L₁ : List ι₁) (L₂ : List ι₂)
    (f : ι₁ → ZMod 2) (g : ι₂ → ZMod 2) :
    ((L₁.flatMap fun a => L₂.map fun b => f a * g b)).sum =
      (L₁.map f).sum * (L₂.map g).sum := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, add_mul]
    rw [ih]
    congr 1
    have hmap : L₂.map (fun b => f a * g b) = (L₂.map g).map (fun c => f a * c) := by
      simp [List.map_map]
    rw [hmap, list_sum_mul_left]

lemma HasDeg.mul {α : Type*} [DecidableEq α] {k₁ k₂ : ℕ} {f g : (α → ZMod 2) → ZMod 2}
    (hf : HasDeg k₁ f) (hg : HasDeg k₂ g) : HasDeg (k₁ + k₂) (fun x => f x * g x) := by
  rcases hf with ⟨L₁, hL₁, hsum₁⟩
  rcases hg with ⟨L₂, hL₂, hsum₂⟩
  refine ⟨L₁.flatMap fun p => L₂.map fun r => (p.1 ∪ r.1, fun x => p.2 x * r.2 x), ?_, ?_⟩
  · intro t ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨p, hp, ht⟩
    rw [List.mem_map] at ht
    rcases ht with ⟨r, hr, rfl⟩
    refine ⟨le_trans (Finset.card_union_le p.1 r.1) (add_le_add (hL₁ p hp).1 (hL₂ r hr).1), ?_⟩
    intro x y hxy
    dsimp only
    have hx1 := (hL₁ p hp).2 x y (fun a ha => hxy a (Finset.mem_union_left r.1 ha))
    have hx2 := (hL₂ r hr).2 x y (fun a ha => hxy a (Finset.mem_union_right p.1 ha))
    rw [hx1, hx2]
  · intro x
    dsimp only
    rw [hsum₁ x, hsum₂ x, List.map_flatMap]
    have hEq : (L₁.flatMap fun p => (L₂.map fun r => (p.1 ∪ r.1, fun y => p.2 y * r.2 y)).map
        fun t => t.2 x) =
        L₁.flatMap fun p => L₂.map fun r => p.2 x * r.2 x := by
      congr 1
      funext p
      simp [List.map_map]
    rw [hEq, list_sum_flatMap_mul]

lemma HasDeg.sum {α ι : Type*} (s : Finset ι) (k : ℕ) (G : ι → (α → ZMod 2) → ZMod 2)
    (hG : ∀ i ∈ s, HasDeg k (G i)) : HasDeg k (fun x => ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (HasDeg.const (α := α) 0).mono (Nat.zero_le k)
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, G i x) =
        fun x => G a x + ∑ i ∈ s, G i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hG a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))

lemma HasDeg.prod {α ι : Type*} [DecidableEq α] (s : Finset ι) (d : ℕ)
    (G : ι → (α → ZMod 2) → ZMod 2) (hG : ∀ i ∈ s, HasDeg d (G i)) :
    HasDeg (s.card * d) (fun x => ∏ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasDeg.const (α := α) 1
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, G i x) =
        fun x => G a x * ∏ i ∈ s, G i x := by
      funext x
      exact Finset.prod_insert ha
    rw [hfun, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hG a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))

lemma sum_eq_zero_of_dependsOn {α : Type*} [Fintype α] [DecidableEq α]
    {D : Finset α} {g : (α → ZMod 2) → ZMod 2}
    (hD : D.card < Fintype.card α) (hg : DependsOn D g) :
    ∑ x : α → ZMod 2, g x = 0 := by
  have hlt : D.card < (Finset.univ : Finset α).card := by simpa using hD
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨a₀, -, ha₀⟩
  refine Finset.sum_involution (fun x _ => Function.update x a₀ (x a₀ + 1)) ?_ ?_ ?_ ?_
  · intro x _
    have hgx : g (Function.update x a₀ (x a₀ + 1)) = g x := by
      apply hg
      intro a ha
      have hne : a ≠ a₀ := fun h => ha₀ (h ▸ ha)
      simp [Function.update, hne]
    rw [hgx, zmod2_add_self]
  · intro x _ _ heq
    have h0 := congrFun heq a₀
    simp only [Function.update_self] at h0
    exact zmod2_add_one_ne_self (x a₀) h0
  · intro _ _
    exact Finset.mem_univ _
  · intro x _
    funext a
    by_cases ha : a = a₀
    · subst ha
      simp [Function.update_self, add_assoc, zmod2_add_self]
    · simp [Function.update, ha]

lemma sum_list_map_swap {β ι : Type*} (s : Finset β) (L : List ι) (f : ι → β → ZMod 2) :
    ∑ x ∈ s, (L.map fun p => f p x).sum = (L.map fun p => ∑ x ∈ s, f p x).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [Finset.sum_add_distrib, ih]

lemma sum_eq_zero_of_hasDeg {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {f : (α → ZMod 2) → ZMod 2}
    (hk : k < Fintype.card α) (hf : HasDeg k f) :
    ∑ x : α → ZMod 2, f x = 0 := by
  rcases hf with ⟨L, hL, hsum⟩
  have h1 : ∑ x : α → ZMod 2, f x = ∑ x : α → ZMod 2, (L.map fun p => p.2 x).sum :=
    Finset.sum_congr rfl fun x _ => hsum x
  rw [h1, sum_list_map_swap]
  suffices h : ∀ (L' : List (Finset α × ((α → ZMod 2) → ZMod 2))),
      (∀ p ∈ L', ∑ x : α → ZMod 2, p.2 x = 0) →
      (L'.map fun p => ∑ x : α → ZMod 2, p.2 x).sum = 0 from
    h L fun p hp => sum_eq_zero_of_dependsOn (lt_of_le_of_lt (hL p hp).1 hk) (hL p hp).2
  intro L'
  induction L' with
  | nil => intro _; simp
  | cons p L' ih =>
    intro hall
    simp only [List.map_cons, List.sum_cons, hall p (by simp), zero_add]
    exact ih fun r hr => hall r (by simp [hr])

-- Bi-additive expansion on F = ZMod 2 × ZMod 2

lemma biadditive_expand (B : F → F → ZMod 2)
    (h0l : ∀ b, B 0 b = 0) (h0r : ∀ a, B a 0 = 0)
    (hal : ∀ a₁ a₂ b, B (a₁ + a₂) b = B a₁ b + B a₂ b)
    (har : ∀ a b₁ b₂, B a (b₁ + b₂) = B a b₁ + B a b₂)
    (a b : F) :
    B a b =
      a.1 * b.1 * B (1, 0) (1, 0) +
      a.1 * b.2 * B (1, 0) (0, 1) +
      a.2 * b.1 * B (0, 1) (1, 0) +
      a.2 * b.2 * B (0, 1) (0, 1) := by
  have hleft1 : ∀ (c : ZMod 2) (y : F), B (c, 0) y = c * B (1, 0) y := by
    intro c y
    rcases zmod2_cases c with rfl | rfl
    · change B 0 y = 0 * B (1, 0) y
      rw [h0l, zero_mul]
    · rw [one_mul]
  have hleft2 : ∀ (c : ZMod 2) (y : F), B (0, c) y = c * B (0, 1) y := by
    intro c y
    rcases zmod2_cases c with rfl | rfl
    · change B 0 y = 0 * B (0, 1) y
      rw [h0l, zero_mul]
    · rw [one_mul]
  have hright1 : ∀ (x : F) (c : ZMod 2), B x (c, 0) = c * B x (1, 0) := by
    intro x c
    rcases zmod2_cases c with rfl | rfl
    · change B x 0 = 0 * B x (1, 0)
      rw [h0r, zero_mul]
    · rw [one_mul]
  have hright2 : ∀ (x : F) (c : ZMod 2), B x (0, c) = c * B x (0, 1) := by
    intro x c
    rcases zmod2_cases c with rfl | rfl
    · change B x 0 = 0 * B x (0, 1)
      rw [h0r, zero_mul]
    · rw [one_mul]
  have ha : a = (a.1, 0) + (0, a.2) := by
    ext <;> simp
  have hb : b = (b.1, 0) + (0, b.2) := by
    ext <;> simp
  conv_lhs => rw [ha, hb]
  rw [hal, har, har]
  rw [hleft1 a.1 (b.1, 0), hleft1 a.1 (0, b.2), hleft2 a.2 (b.1, 0), hleft2 a.2 (0, b.2)]
  rw [hright1 (1, 0) b.1, hright2 (1, 0) b.2, hright1 (0, 1) b.1, hright2 (0, 1) b.2]
  ring

-- Passage indexing and local linear patterns

def passages {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V) (v : V) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => w i = v

lemma sum_incident {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (ends : E → Sym2 V) (hloopless : ∀ e, ¬ (ends e).IsDiag)
    {m : ℕ} (τ : Fin m ≃ E) (w : Fin m → V)
    (htour : ∀ i, ends (τ i) = s(w i, w (finRotate m i)))
    (v : V) (f : Fin m → A) :
    ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f (τ.symm e) =
      ∑ i ∈ passages w v, (f i + f ((finRotate m).symm i)) := by
  have hwne : ∀ i : Fin m, w i ≠ w (finRotate m i) := by
    intro i h
    have hd := hloopless (τ i)
    rw [htour i] at hd
    exact hd (Sym2.mk_isDiag_iff.mpr h)
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f (τ.symm e) =
      ∑ i ∈ Finset.univ.filter (fun i => v ∈ ends (τ i)), f i := by
    refine Finset.sum_nbij (fun e => τ.symm e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa using he
    · intro e₁ _ e₂ _ h
      exact τ.symm.injective h
    · intro i hi
      refine ⟨τ i, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro _ _
      rfl
  rw [h1]
  let A₁ := passages w v
  let A₂ := Finset.univ.filter fun i : Fin m => w (finRotate m i) = v
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [A₁, A₂, passages, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hwne i (hi₁.trans hi₂.symm)
  have hunion : Finset.univ.filter (fun i => v ∈ ends (τ i)) = A₁ ∪ A₂ := by
    ext i
    simp only [A₁, A₂, passages, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      htour i, Sym2.mem_iff, eq_comm]
  rw [hunion, Finset.sum_union hdisj]
  have h2 : ∑ i ∈ A₂, f i = ∑ i ∈ A₁, f ((finRotate m).symm i) := by
    refine Finset.sum_nbij (fun i => finRotate m i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [A₁, A₂, passages, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (finRotate m).injective h
    · intro i hi
      refine ⟨(finRotate m).symm i, ?_, (finRotate m).apply_symm_apply i⟩
      simp only [A₁, A₂, passages, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      rw [(finRotate m).apply_symm_apply i]
      exact hi
    · intro i _
      rw [(finRotate m).symm_apply_apply i]
  rw [h2, ← Finset.sum_add_distrib]

noncomputable def pickTwo {α : Type*} (s : Finset α) (hs : 1 < s.card) : α × α :=
  let h := Finset.one_lt_card.mp hs
  (h.choose, h.choose_spec.2.choose)

lemma pickTwo_mem_left {α : Type*} (s : Finset α) (hs : 1 < s.card) : (pickTwo s hs).1 ∈ s :=
  (Finset.one_lt_card.mp hs).choose_spec.1

lemma pickTwo_mem_right {α : Type*} (s : Finset α) (hs : 1 < s.card) : (pickTwo s hs).2 ∈ s :=
  (Finset.one_lt_card.mp hs).choose_spec.2.choose_spec.1

lemma pickTwo_ne {α : Type*} (s : Finset α) (hs : 1 < s.card) :
    (pickTwo s hs).1 ≠ (pickTwo s hs).2 :=
  (Finset.one_lt_card.mp hs).choose_spec.2.choose_spec.2

noncomputable def localL {m : ℕ} (s : Finset (Fin m)) (hs : 2 ≤ s.card) (i : Fin m) : F → F :=
  if Even s.card then id
  else if i = (pickTwo s (by omega)).1 then rho
  else if i = (pickTwo s (by omega)).2 then rho2
  else id

lemma localL_zero {m : ℕ} (s : Finset (Fin m)) (hs : 2 ≤ s.card) (i : Fin m) :
    localL s hs i 0 = 0 := by
  unfold localL
  split_ifs
  · rfl
  · exact rho_zero
  · exact rho2_zero
  · rfl

lemma localL_add {m : ℕ} (s : Finset (Fin m)) (hs : 2 ≤ s.card) (i : Fin m) (a b : F) :
    localL s hs i (a + b) = localL s hs i a + localL s hs i b := by
  unfold localL
  split_ifs
  · rfl
  · exact rho_add a b
  · exact rho2_add a b
  · rfl

lemma localL_ne_zero {m : ℕ} (s : Finset (Fin m)) (hs : 2 ≤ s.card) (i : Fin m)
    {a : F} (ha : a ≠ 0) : localL s hs i a ≠ 0 := by
  unfold localL
  split_ifs
  · exact ha
  · exact rho_ne_zero ha
  · exact rho2_ne_zero ha
  · exact ha

lemma sum_localL {m : ℕ} (s : Finset (Fin m)) (hs : 2 ≤ s.card) (a : F) :
    ∑ i ∈ s, localL s hs i a = 0 := by
  unfold localL
  split_ifs with hev
  · simp [even_nsmul_F hev]
  · have h1 : 1 < s.card := by omega
    set p := pickTwo s h1
    have hp1 : p.1 ∈ s := pickTwo_mem_left s h1
    have hp2 : p.2 ∈ s := pickTwo_mem_right s h1
    have hne : p.1 ≠ p.2 := pickTwo_ne s h1
    have hp2' : p.2 ∈ s.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, hp2⟩
    have hs1 : ∑ i ∈ s, (if i = p.1 then rho else if i = p.2 then rho2 else id) a =
        rho a + ∑ i ∈ s.erase p.1, (if i = p.1 then rho else if i = p.2 then rho2 else id) a := by
      rw [← Finset.add_sum_erase s _ hp1]
      simp
    rw [hs1]
    have hs2 : ∑ i ∈ s.erase p.1, (if i = p.1 then rho else if i = p.2 then rho2 else id) a =
        rho2 a + ∑ i ∈ (s.erase p.1).erase p.2,
          (if i = p.1 then rho else if i = p.2 then rho2 else id) a := by
      rw [← Finset.add_sum_erase (s.erase p.1) _ hp2']
      simp [hne.symm]
    rw [hs2]
    have hs3 : ∑ i ∈ (s.erase p.1).erase p.2,
        (if i = p.1 then rho else if i = p.2 then rho2 else id) a =
        ∑ _i ∈ (s.erase p.1).erase p.2, a := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : i ≠ p.2 := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi1, hi2]
    rw [hs3, Finset.sum_const]
    have hcard_rem : ((s.erase p.1).erase p.2).card = s.card - 2 := by
      rw [Finset.card_erase_of_mem hp2', Finset.card_erase_of_mem hp1]
      omega
    have hodd : Odd ((s.erase p.1).erase p.2).card := by
      rw [hcard_rem]
      rcases Nat.not_even_iff_odd.mp hev with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    rw [odd_nsmul_F hodd, rho_add_rho2_add_self]

-- Bilinear form beta and balanced states

noncomputable def beta {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (u v : V) (a b : F) : ZMod 2 :=
  ∑ i ∈ passages w u, ∑ j ∈ passages w v,
    if j < i then br (localL (passages w u) (hI u) i a) (localL (passages w v) (hI v) j b) else 0

lemma beta_zero_left {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (u v : V) (b : F) :
    beta w hI u v 0 b = 0 := by
  unfold beta
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp [localL_zero, br_zero_left]

lemma beta_zero_right {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (u v : V) (a : F) :
    beta w hI u v a 0 = 0 := by
  unfold beta
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp [localL_zero, br_zero_right]

lemma beta_add_left {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (u v : V) (a₁ a₂ b : F) :
    beta w hI u v (a₁ + a₂) b = beta w hI u v a₁ b + beta w hI u v a₂ b := by
  unfold beta
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [localL_add, br_add_left]
  · simp

lemma beta_add_right {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (u v : V) (a b₁ b₂ : F) :
    beta w hI u v a (b₁ + b₂) = beta w hI u v a b₁ + beta w hI u v a b₂ := by
  unfold beta
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [localL_add, br_add_right]
  · simp

lemma beta_comm {V : Type} [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) {u v : V} (huv : u ≠ v) (a b : F) :
    beta w hI u v a b = beta w hI v u b a := by
  apply zmod2_eq_of_add_eq_zero
  unfold beta
  rw [Finset.sum_comm (s := passages w v) (t := passages w u)]
  simp only [← Finset.sum_add_distrib]
  have hpair : ∀ i ∈ passages w u, ∀ j ∈ passages w v,
      (if j < i then br (localL (passages w u) (hI u) i a) (localL (passages w v) (hI v) j b) else 0) +
      (if i < j then br (localL (passages w v) (hI v) j b) (localL (passages w u) (hI u) i a) else 0) =
      br (localL (passages w u) (hI u) i a) (localL (passages w v) (hI v) j b) := by
    intro i hi j hj
    have hij : i ≠ j := by
      intro h
      subst h
      simp only [passages, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact huv (hi.symm.trans hj)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot, br_comm]
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  calc
    ∑ i ∈ passages w u, ∑ j ∈ passages w v,
        ((if j < i then br (localL (passages w u) (hI u) i a) (localL (passages w v) (hI v) j b) else 0) +
         (if i < j then br (localL (passages w v) (hI v) j b) (localL (passages w u) (hI u) i a) else 0))
      = ∑ i ∈ passages w u, ∑ j ∈ passages w v,
          br (localL (passages w u) (hI u) i a) (localL (passages w v) (hI v) j b) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i hi j hj
    _ = ∑ i ∈ passages w u,
          br (localL (passages w u) (hI u) i a) (∑ j ∈ passages w v, localL (passages w v) (hI v) j b) :=
        Finset.sum_congr rfl fun i _ => (br_sum_right _ _ _).symm
    _ = 0 := by
        simp [sum_localL, br_zero_right]

noncomputable def Q {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (t : V → F) (u : V) : ZMod 2 :=
  ∑ v ∈ Finset.univ.erase u, beta w hI u v (t u) (t v)

lemma Q_eq_zero_of_zero {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (t : V → F) (u : V) (hu : t u = 0) :
    Q w hI t u = 0 := by
  unfold Q
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [hu, beta_zero_left]

lemma sum_Q_eq_zero {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (t : V → F) :
    ∑ u : V, Q w hI t u = 0 := by
  unfold Q
  have hpair : ∑ u : V, ∑ v ∈ Finset.univ.erase u, beta w hI u v (t u) (t v) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2),
        beta w hI p.1 p.2 (t p.1) (t p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [ne_comm]
  rw [hpair]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [beta_comm w hI hne, zmod2_add_self]
  · intro p hp _ heq
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact hne (congrArg Prod.fst heq).symm
  · intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
  · intro p _
    rfl

def toState {V : Type} [DecidableEq V] (S : Finset V)
    (x : ({u : V // u ∈ S} × Bool) → ZMod 2) (u : V) : F :=
  if h : u ∈ S then (x (⟨u, h⟩, false), x (⟨u, h⟩, true)) else 0

lemma toState_eq_zero_of_notMem {V : Type} [DecidableEq V] (S : Finset V)
    (x : ({u : V // u ∈ S} × Bool) → ZMod 2) {u : V} (hu : u ∉ S) :
    toState S x u = 0 := by
  simp [toState, hu]

lemma hasDeg_Q_toState {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (S : Finset V) (u : V) (hu : u ∈ S) :
    HasDeg 2 (fun x : ({v : V // v ∈ S} × Bool) → ZMod 2 => Q w hI (toState S x) u) := by
  unfold Q
  refine HasDeg.sum (Finset.univ.erase u) 2 _ fun v _ => ?_
  by_cases hv : v ∈ S
  · have hfun : (fun x => beta w hI u v (toState S x u) (toState S x v)) =
        fun x =>
          x (⟨u, hu⟩, false) * x (⟨v, hv⟩, false) * beta w hI u v (1, 0) (1, 0) +
          x (⟨u, hu⟩, false) * x (⟨v, hv⟩, true) * beta w hI u v (1, 0) (0, 1) +
          x (⟨u, hu⟩, true) * x (⟨v, hv⟩, false) * beta w hI u v (0, 1) (1, 0) +
          x (⟨u, hu⟩, true) * x (⟨v, hv⟩, true) * beta w hI u v (0, 1) (0, 1) := by
      funext x
      rw [biadditive_expand (beta w hI u v) (beta_zero_left w hI u v)
        (beta_zero_right w hI u v) (beta_add_left w hI u v) (beta_add_right w hI u v)]
      simp [toState, hu, hv]
    rw [hfun]
    have hterm : ∀ (a b : {v : V // v ∈ S} × Bool) (c : ZMod 2),
        HasDeg 2 (fun x : ({v : V // v ∈ S} × Bool) → ZMod 2 => x a * x b * c) := by
      intro a b c
      exact ((HasDeg.coord a).mul (HasDeg.coord b)).mul (HasDeg.const c)
    exact ((hterm _ _ _).add (hterm _ _ _)).add (hterm _ _ _) |>.add (hterm _ _ _)
  · have hfun : (fun x => beta w hI u v (toState S x u) (toState S x v)) = fun _ => 0 := by
      funext x
      rw [toState_eq_zero_of_notMem S x hv, beta_zero_right]
    rw [hfun]
    exact (HasDeg.const 0).mono (Nat.zero_le 2)

lemma prod_one_add_Q_eq_ite {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (w : Fin m → V)
    (hI : ∀ v, 2 ≤ (passages w v).card) (S : Finset V) (u₀ : V) (hu₀ : u₀ ∈ S)
    (t : V → F) (hsupp : ∀ u, u ∉ S → t u = 0) :
    ∏ u ∈ S.erase u₀, (1 + Q w hI t u) =
      if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0 := by
  by_cases hall : ∀ u, Q w hI t u = 0
  · rw [if_pos hall]
    refine Finset.prod_eq_one fun u _ => ?_
    rw [hall u, add_zero]
  · rw [if_neg hall]
    have hex : ∃ u ∈ S.erase u₀, Q w hI t u ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hall
      intro u
      by_cases hu : u ∈ S
      · by_cases heq : u = u₀
        · subst heq
          have hsum := sum_Q_eq_zero w hI t
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hsum
          have hrest : ∑ v ∈ Finset.univ.erase u, Q w hI t v = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            by_cases hvS : v ∈ S
            · exact hnone v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hvS⟩)
            · exact Q_eq_zero_of_zero w hI t v (hsupp v hvS)
          rw [hrest, add_zero] at hsum
          exact hsum
        · exact hnone u (Finset.mem_erase.mpr ⟨heq, hu⟩)
      · exact Q_eq_zero_of_zero w hI t u (hsupp u hu)
    rcases hex with ⟨u, hu, hne⟩
    have h1 : Q w hI t u = 1 := by
      rcases zmod2_cases (Q w hI t u) with h0 | h1
      · exact (hne h0).elim
      · exact h1
    refine Finset.prod_eq_zero hu ?_
    rw [h1]
    decide

lemma count_balanced_supported_nonempty {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (w : Fin m → V) (hI : ∀ v, 2 ≤ (passages w v).card) (S : Finset V) (hS : S.Nonempty) :
    ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ S → t u = 0),
      (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) = 0 := by
  rcases hS with ⟨u₀, hu₀⟩
  have hbij :
      ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ S → t u = 0),
        (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) =
      ∑ x : ({u : V // u ∈ S} × Bool) → ZMod 2,
        (if ∀ u, Q w hI (toState S x) u = 0 then (1 : ZMod 2) else 0) := by
    symm
    refine Finset.sum_nbij (fun x => toState S x) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => toState_eq_zero_of_notMem S x hu⟩
    · intro x₁ _ x₂ _ h
      funext ⟨⟨u, hu⟩, b⟩
      have hu_eq := congrFun h u
      simp only [toState, dif_pos hu] at hu_eq
      cases b
      · exact congrArg Prod.fst hu_eq
      · exact congrArg Prod.snd hu_eq
    · intro t ht
      have hsupp : ∀ u, u ∉ S → t u = 0 := (Finset.mem_filter.mp ht).2
      refine ⟨fun p => if p.2 then (t p.1.1).2 else (t p.1.1).1, Finset.mem_univ _, ?_⟩
      funext u
      by_cases hu : u ∈ S
      · simp [toState, hu]
      · simp [toState, hu, hsupp u hu]
    · intro _ _
      rfl
  rw [hbij]
  have hprod :
      ∑ x : ({u : V // u ∈ S} × Bool) → ZMod 2,
        (if ∀ u, Q w hI (toState S x) u = 0 then (1 : ZMod 2) else 0) =
      ∑ x : ({u : V // u ∈ S} × Bool) → ZMod 2,
        ∏ u ∈ S.erase u₀, (1 + Q w hI (toState S x) u) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (prod_one_add_Q_eq_ite w hI S u₀ hu₀ (toState S x)
      (fun u hu => toState_eq_zero_of_notMem S x hu)).symm
  rw [hprod]
  have hdeg : HasDeg ((S.erase u₀).card * 2)
      (fun x : ({u : V // u ∈ S} × Bool) → ZMod 2 =>
        ∏ u ∈ S.erase u₀, (1 + Q w hI (toState S x) u)) := by
    refine HasDeg.prod (S.erase u₀) 2 _ fun u hu => ?_
    exact ((HasDeg.const 1).mono (Nat.zero_le 2)).add
      (hasDeg_Q_toState w hI S u (Finset.mem_of_mem_erase hu))
  have hlt : (S.erase u₀).card * 2 < Fintype.card ({u : V // u ∈ S} × Bool) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Finset.card_erase_of_mem hu₀]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    omega
  exact sum_eq_zero_of_hasDeg hlt hdeg

lemma count_balanced_supported_empty {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (w : Fin m → V) (hI : ∀ v, 2 ≤ (passages w v).card) :
    ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ (∅ : Finset V) → t u = 0),
      (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) = 1 := by
  have hfilt : (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ (∅ : Finset V) → t u = 0) =
      {(0 : V → F)} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, forall_const, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h u => by rw [h]; rfl⟩
  rw [hfilt, Finset.sum_singleton]
  have hQ0 : ∀ u, Q w hI (0 : V → F) u = 0 := fun u => Q_eq_zero_of_zero w hI 0 u rfl
  simp [hQ0]

lemma exists_nonzero_balanced {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (w : Fin m → V) (hI : ∀ v, 2 ≤ (passages w v).card) :
    ∃ t : V → F, (∀ u, t u ≠ 0) ∧ (∀ u, Q w hI t u = 0) := by
  have hsum :
      ∑ t : V → F,
        (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) *
        (∏ u : V, (1 + if t u = 0 then (1 : ZMod 2) else 0)) = 1 := by
    have hexp :
        ∑ t : V → F,
          (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) *
          (∏ u : V, (1 + if t u = 0 then (1 : ZMod 2) else 0)) =
        ∑ T : Finset V,
          ∑ t : V → F,
            (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) *
            (∏ u ∈ T, if t u = 0 then (1 : ZMod 2) else 0) := by
      simp_rw [Finset.prod_one_add, Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
    rw [hexp]
    have hinner : ∀ T : Finset V,
        ∑ t : V → F,
          (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) *
          (∏ u ∈ T, if t u = 0 then (1 : ZMod 2) else 0) =
        ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ Tᶜ → t u = 0),
          (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) := by
      intro T
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hT : ∀ u ∈ T, t u = 0
      · have hTc : ∀ u, u ∉ Tᶜ → t u = 0 := by
          intro u hu
          rw [Finset.mem_compl, not_not] at hu
          exact hT u hu
        rw [if_pos hTc]
        have hprod1 : ∏ u ∈ T, (if t u = 0 then (1 : ZMod 2) else 0) = 1 :=
          Finset.prod_eq_one fun u hu => by simp [hT u hu]
        rw [hprod1, mul_one]
      · have hTc : ¬ ∀ u, u ∉ Tᶜ → t u = 0 := by
          intro h
          apply hT
          intro u hu
          exact h u (by simp [hu])
        rw [if_neg hTc]
        push Not at hT
        rcases hT with ⟨u, hu, hne⟩
        have hprod0 : ∏ v ∈ T, (if t v = 0 then (1 : ZMod 2) else 0) = 0 :=
          Finset.prod_eq_zero hu (by simp [hne])
        rw [hprod0, mul_zero]
    simp_rw [hinner]
    have hcompl :
        ∑ T : Finset V,
          ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ Tᶜ → t u = 0),
            (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) =
        ∑ S : Finset V,
          ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ S → t u = 0),
            (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) := by
      refine Finset.sum_nbij (fun T => Tᶜ) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ _ T₂ _ h; exact compl_injective h
      · intro S _; exact ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩
      · intro _ _; rfl
    rw [hcompl]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset V))]
    rw [count_balanced_supported_empty w hI]
    have hrest :
        ∑ S ∈ (Finset.univ : Finset (Finset V)).erase ∅,
          ∑ t ∈ (Finset.univ : Finset (V → F)).filter (fun t => ∀ u, u ∉ S → t u = 0),
            (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      exact count_balanced_supported_nonempty w hI S hne
    rw [hrest, add_zero]
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ t : V → F,
        (if ∀ u, Q w hI t u = 0 then (1 : ZMod 2) else 0) *
        (∏ u : V, (1 + if t u = 0 then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hnz : ∀ u, t u ≠ 0
    · rcases hnone t hnz with ⟨u, hu⟩
      have hnotQ : ¬ ∀ v, Q w hI t v = 0 := fun h => hu (h u)
      simp [hnotQ]
    · push Not at hnz
      rcases hnz with ⟨u, hu⟩
      have hprod0 : ∏ v : V, (1 + if t v = 0 then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        rw [if_pos hu]
        decide
      rw [hprod0, mul_zero]
  rw [hzero] at hsum
  exact zero_ne_one hsum

-- Rotation index helper

lemma finRotate_symm_val {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((finRotate m).symm i).val = if i.val = 0 then m - 1 else i.val - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hi : i.val = 0 := by omega
    have hk : ((finRotate 1).symm i).val = 0 := by omega
    rw [hi, hk]
    simp
  · have : NeZero m := ⟨by omega⟩
    set k := (finRotate m).symm i
    have hk : finRotate m k = i := (finRotate m).apply_symm_apply i
    have h1val : (1 : Fin m).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hval : i.val = (k.val + 1) % m := by
      have := congrArg Fin.val hk
      rw [finRotate_apply, Fin.val_add, h1val] at this
      exact this.symm
    by_cases hkm : k.val + 1 = m
    · rw [hkm, Nat.mod_self] at hval
      rw [if_pos hval]
      omega
    · have hmod : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hval
      have hi0 : i.val ≠ 0 := by omega
      rw [if_neg hi0]
      omega

-- Cycle decomposition of even edge sets

lemma even_decomp {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) (hS : IsEven ends S) :
    ∃ P : Finset (Finset E),
      (∀ C ∈ P, IsCycle ends C) ∧
      (∀ C ∈ P, C ⊆ S) ∧
      (∀ e ∈ S, ∃! C, C ∈ P ∧ e ∈ C) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let cands := S.powerset.filter fun C => C.Nonempty ∧ IsEven ends C
      have hScand : S ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), hne, hS⟩
      rcases Finset.exists_min_image cands Finset.card ⟨S, hScand⟩ with ⟨C, hCmem, hCmin⟩
      have hCsub : C ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
      have hCne : C.Nonempty := (Finset.mem_filter.mp hCmem).2.1
      have hCeven : IsEven ends C := (Finset.mem_filter.mp hCmem).2.2
      have hCcyc : IsCycle ends C := by
        refine ⟨hCne, hCeven, ?_⟩
        intro C' hC'sub hC'ne hC'even
        have hC'cand : C' ∈ cands :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hC'sub.trans hCsub), hC'ne, hC'even⟩
        exact Finset.eq_of_subset_of_card_le hC'sub (hCmin C' hC'cand)
      have hrem_even : IsEven ends (S \ C) := by
        intro v
        have hfilt : (S \ C).filter (fun e => v ∈ ends e) =
            S.filter (fun e => v ∈ ends e) \ C.filter (fun e => v ∈ ends e) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          tauto
        rw [hfilt]
        have hsub_f : C.filter (fun e => v ∈ ends e) ⊆ S.filter (fun e => v ∈ ends e) :=
          Finset.filter_subset_filter _ hCsub
        have hcard_add := Finset.card_sdiff_add_card_eq_card hsub_f
        rcases hS v with ⟨a, ha⟩
        rcases hCeven v with ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        omega
      have hlt : S \ C ⊂ S := Finset.sdiff_ssubset hCsub hCne
      rcases ih (S \ C) hlt hrem_even with ⟨P', hP'cyc, hP'sub, hP'uniq⟩
      refine ⟨insert C P', ?_, ?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact hCcyc
        · exact hP'cyc D hD'
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact hCsub
        · exact (hP'sub D hD').trans Finset.sdiff_subset
      · intro e he
        by_cases heC : e ∈ C
        · refine ⟨C, ⟨Finset.mem_insert_self C P', heC⟩, ?_⟩
          intro D ⟨hD, heD⟩
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · rfl
          · have heSdiff := hP'sub D hD' heD
            exact ((Finset.mem_sdiff.mp heSdiff).2 heC).elim
        · have heSdiff : e ∈ S \ C := Finset.mem_sdiff.mpr ⟨he, heC⟩
          rcases hP'uniq e heSdiff with ⟨D, ⟨hDP', heD⟩, hDuniq⟩
          refine ⟨D, ⟨Finset.mem_insert_of_mem hDP', heD⟩, ?_⟩
          intro D' ⟨hD', heD'⟩
          rcases Finset.mem_insert.mp hD' with rfl | hD'P'
          · exact (heC heD').elim
          · exact hDuniq D' ⟨hD'P', heD'⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, by simp, by simp, by simp⟩

end SabidussiProof

theorem OMA.solution : type_of% @OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr.main := by
  intro V E _ _ _ _ ends hloopless hdeg m τ w htour
  open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr SabidussiProof in
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, by simp, ?_, by simp⟩
    intro e
    exact Fin.elim0 (τ.symm e)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hI : ∀ v : V, 2 ≤ (passages w v).card := by
      intro v
      have hsum := sum_incident ends hloopless τ w htour v (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.reduceAdd, mul_two] at hsum
      have hd := hdeg v
      omega
    rcases exists_nonzero_balanced w hI with ⟨t, ht_ne, ht_Q⟩
    let y : Fin m → F := fun i => localL (passages w (w i)) (hI (w i)) i (t (w i))
    let x : Fin m → F := fun i => ∑ j ∈ Finset.univ.filter (· ≤ i), y j
    let prev : Fin m → F := fun i => ∑ j ∈ Finset.univ.filter (· < i), y j
    have hy_ne : ∀ i : Fin m, y i ≠ 0 := fun i =>
      localL_ne_zero (passages w (w i)) (hI (w i)) i (ht_ne (w i))
    have hy_sum_v : ∀ v : V, ∑ i ∈ passages w v, y i = 0 := by
      intro v
      have hcongr : ∑ i ∈ passages w v, y i =
          ∑ i ∈ passages w v, localL (passages w v) (hI v) i (t v) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hwi : w i = v := (Finset.mem_filter.mp hi).2
        simp only [y, hwi]
      rw [hcongr, sum_localL]
    have hy_sum_all : ∑ i : Fin m, y i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := w) (f := y) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_eq_zero fun v _ => hy_sum_v v
    have hx_prev : ∀ i : Fin m, x ((finRotate m).symm i) = prev i := by
      intro i
      have hval := finRotate_symm_val hm_pos i
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0] at hval
        have hprev0 : prev i = 0 := by
          unfold prev
          refine Finset.sum_eq_zero fun j hj => ?_
          have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          omega
        have hxfull : x ((finRotate m).symm i) = ∑ j : Fin m, y j := by
          unfold x
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          omega
        rw [hxfull, hy_sum_all, hprev0]
      · rw [if_neg hi0] at hval
        unfold x prev
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
        omega
    have hx_eq : ∀ i : Fin m, x i = prev i + y i := by
      intro i
      unfold x prev
      have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
      have hnot : i ∉ Finset.univ.filter (· < i) := by simp
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hx_add_symm : ∀ i : Fin m, x i + x ((finRotate m).symm i) = y i := by
      intro i
      rw [hx_prev i, hx_eq i]
      rw [add_comm (prev i) (y i), add_assoc, f_add_self, add_zero]
    have hx_ne_rot : ∀ i : Fin m, x i ≠ x (finRotate m i) := by
      intro i h
      have hk := hx_add_symm (finRotate m i)
      rw [Equiv.symm_apply_apply] at hk
      rw [← h, f_add_self] at hk
      exact hy_ne (finRotate m i) hk.symm
    let χ : E → F := fun e => x (τ.symm e)
    have hcolor_even : ∀ c : F, IsEven ends (Finset.univ.filter fun e => χ e = c) := by
      intro c v
      let Sv := Finset.univ.filter fun e : E => v ∈ ends e
      have hfilt_eq : (Finset.univ.filter fun e => χ e = c).filter (fun e => v ∈ ends e) =
          Sv.filter (fun e => χ e = c) := by
        ext e
        simp [Sv, and_comm]
      rw [hfilt_eq]
      refine four_color_parity Sv χ ?_ ?_ ?_ c
      · have hcard := sum_incident ends hloopless τ w htour v (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.reduceAdd] at hcard
        exact ⟨(passages w v).card, by rw [← mul_two]; exact hcard⟩
      · have hsum := sum_incident ends hloopless τ w htour v x
        change ∑ e ∈ Sv, x (τ.symm e) = 0
        rw [hsum]
        calc
          ∑ i ∈ passages w v, (x i + x ((finRotate m).symm i))
            = ∑ i ∈ passages w v, y i :=
              Finset.sum_congr rfl fun i _ => hx_add_symm i
          _ = 0 := hy_sum_v v
      · have hqsum := sum_incident ends hloopless τ w htour v (fun i => q (x i))
        change ∑ e ∈ Sv, q (x (τ.symm e)) = 0
        rw [hqsum]
        have hterm : ∀ i : Fin m, q (x i) + q (x ((finRotate m).symm i)) =
            q (y i) + ∑ j ∈ Finset.univ.filter (· < i), br (y i) (y j) := by
          intro i
          rw [hx_prev i, hx_eq i, q_add]
          have hcancel : q (prev i) + q (y i) + br (prev i) (y i) + q (prev i) =
              q (y i) + br (prev i) (y i) := by
            have hz := zmod2_add_self (q (prev i))
            calc
              q (prev i) + q (y i) + br (prev i) (y i) + q (prev i)
                = (q (prev i) + q (prev i)) + (q (y i) + br (prev i) (y i)) := by ring
              _ = q (y i) + br (prev i) (y i) := by rw [hz, zero_add]
          rw [hcancel]
          congr 1
          rw [br_comm, br_sum_right]
        calc
          ∑ i ∈ passages w v, (q (x i) + q (x ((finRotate m).symm i)))
            = ∑ i ∈ passages w v, (q (y i) + ∑ j ∈ Finset.univ.filter (· < i), br (y i) (y j)) :=
              Finset.sum_congr rfl fun i _ => hterm i
          _ = (∑ i ∈ passages w v, q (y i)) +
              ∑ i ∈ passages w v, ∑ j ∈ Finset.univ.filter (· < i), br (y i) (y j) :=
              Finset.sum_add_distrib
          _ = (∑ i ∈ passages w v, q (y i)) +
              ∑ u : V, ∑ i ∈ passages w v, ∑ j ∈ (passages w u).filter (· < i), br (y i) (y j) := by
              congr 1
              have hsplit : ∀ i : Fin m,
                  ∑ j ∈ Finset.univ.filter (· < i), br (y i) (y j) =
                  ∑ u : V, ∑ j ∈ (passages w u).filter (· < i), br (y i) (y j) := by
                intro i
                rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (· < i))
                  (t := Finset.univ) (g := w) (f := fun j => br (y i) (y j))
                  (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun _ _ => rfl
                ext j
                simp [passages, and_comm]
              simp_rw [hsplit]
              exact Finset.sum_comm
          _ = ((∑ i ∈ passages w v, q (y i)) +
                ∑ i ∈ passages w v, ∑ j ∈ (passages w v).filter (· < i), br (y i) (y j)) +
              ∑ u ∈ Finset.univ.erase v,
                ∑ i ∈ passages w v, ∑ j ∈ (passages w u).filter (· < i), br (y i) (y j) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_assoc]
          _ = q (∑ i ∈ passages w v, y i) + Q w hI t v := by
              congr 1
              · exact (q_sum (passages w v) y).symm
              · unfold Q beta
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i hi => ?_
                have hwi : w i = v := (Finset.mem_filter.mp hi).2
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hwj : w j = u := (Finset.mem_filter.mp hj).2
                split_ifs
                · simp only [y, hwi, hwj]
                · rfl
          _ = 0 := by
              rw [hy_sum_v v, q_zero, ht_Q v, add_zero]
    have hdecomp : ∀ c : F, ∃ P : Finset (Finset E),
        (∀ C ∈ P, IsCycle ends C) ∧
        (∀ C ∈ P, C ⊆ Finset.univ.filter fun e => χ e = c) ∧
        (∀ e ∈ Finset.univ.filter fun e => χ e = c, ∃! C, C ∈ P ∧ e ∈ C) :=
      fun c => even_decomp ends _ (hcolor_even c)
    choose Pc hPc_cyc hPc_sub hPc_uniq using hdecomp
    refine ⟨Finset.univ.biUnion Pc, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_biUnion.mp hC with ⟨c, -, hCc⟩
      exact hPc_cyc c C hCc
    · intro e
      have he : e ∈ Finset.univ.filter fun e' => χ e' = χ e := by simp
      rcases hPc_uniq (χ e) e he with ⟨C, ⟨hCP, heC⟩, hCuniq⟩
      refine ⟨C, ⟨Finset.mem_biUnion.mpr ⟨χ e, Finset.mem_univ _, hCP⟩, heC⟩, ?_⟩
      intro D ⟨hDP, heD⟩
      rcases Finset.mem_biUnion.mp hDP with ⟨c, -, hDc⟩
      have hec : χ e = c := (Finset.mem_filter.mp (hPc_sub c D hDc heD)).2
      subst hec
      exact hCuniq D ⟨hDc, heD⟩
    · intro C hC i ⟨hi1, hi2⟩
      rcases Finset.mem_biUnion.mp hC with ⟨c, -, hCc⟩
      have h1 : χ (τ i) = c := (Finset.mem_filter.mp (hPc_sub c C hCc hi1)).2
      have h2 : χ (τ (finRotate m i)) = c := (Finset.mem_filter.mp (hPc_sub c C hCc hi2)).2
      have hxeq : x i = x (finRotate m i) := by
        simpa [χ] using h1.trans h2.symm
      exact hx_ne_rot i hxeq
