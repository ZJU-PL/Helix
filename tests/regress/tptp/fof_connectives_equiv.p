fof(c_nand, conjecture,
    ((p ~& q) <=> ~(p & q))
  & ((p ~| q) <=> ~(p | q))
  & ((p <~> q) <=> ~(p <=> q))
  & ((p <= q) <=> (q => p))
  & ((p & $true) <=> p)
  & ((p | $false) <=> p)).
