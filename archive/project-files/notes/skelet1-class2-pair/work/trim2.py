# shared: cap the bottom plain-digit run by deleting middle digits
def capmid(it,m_top=12,m_bot=48):
    j=len(it)
    while j>0 and isinstance(it[j-1],tuple) and len(it[j-1])==3: j-=1
    run=it[j:]
    if len(run)<=m_top+m_bot: return it
    return it[:j]+run[:m_top]+run[-m_bot:]
