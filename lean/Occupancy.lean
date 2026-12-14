import Envelope

/-! Probability of visiting all u marked boxes in s uniform draws from k
boxes. The credit is the correction for stopping before the last hit. -/
namespace ProjectB.TerminalLoss
noncomputable section

def allHit (k : ℕ) : ℕ → ℕ → ℝ
  | 0, u => if u = 0 then 1 else 0
  | s+1, u => allHit k s u + (u:ℝ)/k * (allHit k s (u-1) - allHit k s u)

def credit (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 - 1/(n:ℝ)
  | u+2 => credit n (u+1) / n

end
end ProjectB.TerminalLoss
