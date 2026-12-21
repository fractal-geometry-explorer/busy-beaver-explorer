import json,sys
rounds=sys.argv[1]  # e.g. "2.1&middot;10<sup>13</sup>"
date=sys.argv[2]    # e.g. "9 December"
p='status.json'; j=json.load(open(p))
j['asof']=f"Status as of {date} 2026."
v=j['verdict'][0]; i=v.index("A halt hunt on the round map")
j['verdict'][0]=v[:i]+f"A faster halt hunt on the round map is running toward 10<sup>15</sup> rounds (at {rounds} on {date}, no halt)."
h=j['halting_odds']; h['asof']=f"{date} 2026"
h['p_hunt']="about 0.5 for the hunt to 10^15 rounds (112 times the 8.9*10^12 run upstream; 1 - e^(-0.35*2.05))"
for cl in j['claims']:
    if cl['title']=="Halt hunt on the round map":
        cl['text']=(f"<code>c/hunt_fast.c</code> iterates the round map in the variables S = x + c and d = c &minus; 2x + 2 with a branch-free select "
          f"(6.5&middot;10<sup>8</sup> rounds a second, 5 times <code>c/hunt.c</code>, which it matches on 10<sup>10</sup> rounds from round 2.03&middot;10<sup>13</sup>) "
          f"as a resumable job toward 10<sup>15</sup> rounds: {rounds} rounds done, no halt, on {date}. The wiki's analysis reports no halt in 8.9&middot;10<sup>12</sup>. "
          "If the model is right, the stretch from 8.9&middot;10<sup>12</sup> to 10<sup>15</sup> holds a halt with probability about 0.5.")
        cl['where']="<code>c/hunt_fast.c</code>, <code>c/hunt.c</code>, <code>py/hunt_verify.py</code>"
    if cl['level']=='open' and cl['title'].startswith('Does it halt'):
        t=cl['text']; i=t.index("<b>Next step")
        cl['text']=t[:i]+f"<b>Next step ({date} 2026).</b> Finish the halt hunt to 10<sup>15</sup> rounds (at {rounds} on {date}; about 17 core-days at 6.5&middot;10<sup>8</sup> rounds a second). The round map is proved from the machine itself, so a halt found there is a halt of the machine."
json.dump(j,open(p,'w'),indent=1,ensure_ascii=False); open(p,'a').write('\n')
