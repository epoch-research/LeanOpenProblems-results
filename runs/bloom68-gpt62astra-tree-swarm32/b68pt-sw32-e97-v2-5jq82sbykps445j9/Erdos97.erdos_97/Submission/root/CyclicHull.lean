import FormalConjecturesUtil

namespace E97Cert

private theorem chainIncrease (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b)
    (hg : ∀ k, a ≤ k → k < b → f k < f (k+1)) : f a ≤ f b := by
  induction b with
  | zero => have e : a = 0 := by omega
            rw [e]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    · exact (ih (by omega) (fun k hk hl => hg k hk (by omega))).trans
        (hg b (by omega) (by omega)).le

private theorem chainIncreaseLT (f : ℕ → ℝ) {a b : ℕ} (h : a < b)
    (hg : ∀ k, a ≤ k → k < b → f k < f (k+1)) : f a < f b :=
  (hg a (by omega) h).trans_le (chainIncrease f (a:=a+1) (b:=b) (by omega)
    (fun k hk hl => hg k (by omega) hl))

/-- A continuous-height functional on a discrete concave chain attains
    its minimum at an endpoint (no interpolation needed). -/
private theorem aboveEndpoints (y s : ℕ → ℝ) {n : ℕ} (t : ℝ)
    (hs : ∀ k, k+1 < n → s (k+1) < s k)
    (hp : ∀ k, k < n → t < s k → y k < y (k+1))
    (hm : ∀ k, k < n → s k < t → y (k+1) < y k)
    (_hz : ∀ k, k < n → s k = t → y (k+1) = y k)
    (i : ℕ) (hi : i ≤ n) : min (y 0) (y n) ≤ y i := by
  by_cases e : i = n
  · rw [e]; exact min_le_right _ _
  by_cases h : t ≤ s i
  · refine (min_le_left _ _).trans ?_
    exact chainIncrease y (by omega) fun k _ hk => hp k (by omega)
      (h.trans_lt (chainIncreaseLT (fun j => -s j) (a:=k) (b:=i) hk (fun j _ hj => by
        simpa using hs j (by omega)) |> neg_lt_neg_iff.mp))
  · refine (min_le_right _ _).trans ?_
    have a := chainIncrease (fun k => -y k) (a:=i) (b:=n) hi (fun k hk hl => by
      apply neg_lt_neg
      apply hm k hl
      have v := chainIncrease (fun j => -s j) (a:=i) (b:=k) hk (fun j hj hj' => by
        simpa using hs j (by omega))
      exact (neg_le_neg_iff.mp v).trans_lt (lt_of_not_ge h))
    exact neg_le_neg_iff.mp a

private theorem exposeLower {n : ℕ} (x y X Y : ℕ → ℝ)
    (xzero : x 0 = X 0) (yzero : y 0 = Y 0) (xend : x n = X n) (yend : y n = Y n)
    (dx : ∀ k < n, x k < x (k+1)) (dX : ∀ k < n, X k < X (k+1))
    (det : ∀ k, k+1 < n → (x (k+1)-x k)*(y (k+2)-y (k+1)) > (y (k+1)-y k)*(x (k+2)-x (k+1)))
    (Det : ∀ k, k+1 < n → (X (k+1)-X k)*(Y (k+2)-Y (k+1)) < (Y (k+1)-Y k)*(X (k+2)-X (k+1)))
    {i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    ∃ t : ℝ, (∀ j, j≤n → j≠i → t*x j-y j < t*x i-y i) ∧
      (∀ j, j≤n → t*X j-Y j < t*x i-y i) := by
  let s (k : ℕ) := (y (k+1) - y k)/(x (k+1) - x k)
  let S (k : ℕ) := (Y (k+1) - Y k)/(X (k+1) - X k)
  have sp (k : ℕ) (hk : k+1 < n) : s k < s (k+1) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (dx k (by omega))) (sub_pos.mpr (dx (k+1) hk))).mpr
    simpa only [mul_comm] using det k hk
  have Sp (k : ℕ) (hk : k+1 < n) : S (k+1) < S k := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (dX (k+1) hk)) (sub_pos.mpr (dX k (by omega)))).mpr
    simpa only [mul_comm] using Det k hk
  let t := (s (i-1) + s i)/2
  have prev (k : ℕ) (hk : k < i) : s k < t := by
    have a := chainIncrease s (a:=k) (b:=i-1) (by omega) (fun j hj hj' => sp j (by omega))
    have c := sp (i-1) (by omega)
    rw [show i - 1 + 1 = i by omega] at c
    dsimp [t]; linarith
  have post (k : ℕ) (hk : i ≤ k) (h : k < n) : t < s k := by
    have a := chainIncrease s (a:=i) (b:=k) hk (fun j hj hj' => sp j (by omega))
    have c := sp (i-1) (by omega)
    rw [show i - 1 + 1 = i by omega] at c
    dsimp [t]; linarith
  let f (j : ℕ) := y j-t*x j
  have lo (j : ℕ) (hj : j ≤ n) (hd : j ≠ i) : f i < f j := by
    rcases lt_or_gt_of_ne hd with lt|gt
    · have a := chainIncreaseLT (fun k => -(f k)) (a:=j) (b:=i) lt fun k hk hk' => by
        apply neg_lt_neg
        have b := (div_lt_iff₀ (sub_pos.mpr (dx k (by omega)))).mp (prev k hk')
        dsimp [f]; linarith
      exact neg_lt_neg_iff.mp a
    · exact chainIncreaseLT f gt fun k hk hk' => by
        have b := (lt_div_iff₀ (sub_pos.mpr (dx k (by omega)))).mp (post k hk (by omega))
        dsimp [f]; linarith
  let F (j : ℕ) := Y j-t*X j
  have env (j : ℕ) (hj : j ≤ n) : min (F 0) (F n) ≤ F j := by
    refine aboveEndpoints F S t Sp ?_ ?_ ?_ j hj
    · intro k h v; have p := (lt_div_iff₀ (sub_pos.mpr (dX k h))).mp v
      dsimp [F]; linarith
    · intro k h v; have p := (div_lt_iff₀ (sub_pos.mpr (dX k h))).mp v
      dsimp [F]; linarith
    · intro k h v; have p := (div_eq_iff (sub_ne_zero.mpr (dX k h).ne')).mp v
      dsimp [F]; linarith
  refine ⟨t, fun j h hd => ?_, fun j h => ?_⟩
  · have a := lo j h hd; dsimp [f] at a; linarith
  · have p0 := lo 0 (by omega) (by omega); have pn := lo n (by omega) (by omega)
    have c : f i < min (F 0) (F n) := lt_min (by simpa [F,f,←xzero,←yzero] using p0)
      (by simpa [F,f,←xend,←yend] using pn)
    have v := c.trans_le (env j h); dsimp [f,F] at v; linarith

/-- A closed polygon with two monotone horizontal chains and positive local
turns strictly exposes every vertex by some real linear functional. -/
theorem cyclic_exposed (n : ℕ) (hn : 0 < n) (w : ℕ → ℂ) (wrap : w (2*n) = w 0)
    (hxlo : ∀ k < n, (w k).re < (w (k+1)).re)
    (hxhi : ∀ k, n ≤ k → k < 2*n → (w (k+1)).re < (w k).re)
    (hdet : ∀ k, k+1 < 2*n → ((w (k+1)).re - (w k).re)*((w (k+2)).im - (w (k+1)).im)
      > ((w (k+1)).im-(w k).im)*((w (k+2)).re-(w (k+1)).re))
    (i : ℕ) (hi : i < 2*n) : ∃ u v : ℝ, ∀ j, j < 2*n → j ≠ i →
      u*(w j).re + v*(w j).im < u*(w i).re + v*(w i).im := by
  let x j := (w j).re
  let y j := (w j).im
  let X j := x (2*n-j)
  let Y j := y (2*n-j)
  have xzero : x 0 = X 0 := by simp [X, x, wrap]
  have yzero : y 0 = Y 0 := by simp [Y, y, wrap]
  have xend : x n = X n := by simp only [X, show 2*n-n=n by omega]
  have yend : y n = Y n := by simp only [Y, show 2*n-n=n by omega]
  have dX (k : ℕ) (h : k < n) : X k < X (k+1) := by
    have H := hxhi (2*n-(k+1)) (by omega) (by omega)
    rwa [show 2*n-(k+1)+1=2*n-k by omega] at H
  have D (k : ℕ) (h : k+1 < n) : (X (k+1)-X k)*(Y (k+2)-Y (k+1))
      < (Y (k+1)-Y k)*(X (k+2)-X (k+1)) := by
    have H := hdet (2*n-(k+2)) (by omega)
    rw [show 2*n-(k+2)+1=2*n-(k+1) by omega, show 2*n-(k+2)+2=2*n-k by omega] at H
    dsimp [X,Y,x,y]; nlinarith only [H]
  by_cases zi : i=0
  · subst i
    refine ⟨-1,0,fun j hj hd => ?_⟩
    have p : x 0 < x j := by
      by_cases h : j ≤ n
      · exact chainIncreaseLT x (by omega) fun k _ hk => hxlo k (by omega)
      · have v := chainIncreaseLT X (a:=0) (b:=2*n-j) (by omega) (fun k _ hk => dX k (by omega))
        rw [←xzero, show X (2*n-j)=x j by simp only [X, show 2*n-(2*n-j)=j by omega]] at v
        exact v
    dsimp [x] at p; linarith
  by_cases ni : i=n
  · subst i
    refine ⟨1,0,fun j hj hd => ?_⟩
    have p : x j < x n := by
      by_cases h : j ≤ n
      · exact chainIncreaseLT x (by omega) fun k _ hk => hxlo k hk
      · have v := chainIncreaseLT X (a:=2*n-j) (b:=n) (by omega) (fun k hk hk' => dX k hk')
        rw [←xend, show X (2*n-j)=x j by simp only [X, show 2*n-(2*n-j)=j by omega]] at v
        exact v
    dsimp [x] at p; linarith
  have d (k : ℕ) (h : k+1 < n) : (x (k+1)-x k)*(y (k+2)-y (k+1))
      > (y (k+1)-y k)*(x (k+2)-x (k+1)) := hdet k (by omega)
  by_cases isLo : i < n
  · obtain ⟨t,hl,hu⟩ := exposeLower x y X Y xzero yzero xend yend hxlo dX d D
      (i:=i) (by omega) isLo
    refine ⟨t,-1,fun j hj hd => ?_⟩
    by_cases h : j ≤ n
    · have p := hl j h hd; dsimp [x,y] at p; linarith
    · have p := hu (2*n-j) (by omega); dsimp only [X,Y] at p
      rw [show 2*n-(2*n-j)=j by omega] at p; dsimp [x,y] at p; linarith
  · let ny j := -(y j)
    let nY j := -(Y j)
    obtain ⟨t,hl,hu⟩ := exposeLower X nY x ny xzero.symm (congrArg Neg.neg yzero.symm)
      xend.symm (congrArg Neg.neg yend.symm) dX hxlo
      (fun k h => by dsimp [nY]; nlinarith only [D k h])
      (fun k h => by dsimp [ny]; nlinarith only [d k h]) (i:=2*n-i) (by omega) (by omega)
    refine ⟨t,1,fun j hj hd => ?_⟩
    by_cases h : j ≤ n
    · have p := hu j h; dsimp only [ny,nY,X,Y] at p
      rw [show 2*n-(2*n-i)=i by omega] at p; dsimp [x,y] at p; linarith
    · have p := hl (2*n-j) (by omega) (by omega); dsimp only [ny,nY,X,Y] at p
      rw [show 2*n-(2*n-i)=i by omega, show 2*n-(2*n-j)=j by omega] at p
      dsimp [x,y] at p; linarith

end E97Cert
