from verify import *
rows=json.loads(Path(__file__).with_name('anchor.json').read_text())
assert len(rows)==1
row=rows[0]
i,a,b,v,X=row
assert a==329802 and b==329803 and X==5
assert d_interval(a)[1]*50<9*F<d_interval(b)[0]*50
certify(row)
p,B=polynomial(v)
counts.clear()
compare(B,b,relative=(a,{1:40,4:100,8:300}))
print('Anchor rho=16/25 verified: relative margin >= .04*m^2+.10*m^8+.30*m^16.',dict(counts))
